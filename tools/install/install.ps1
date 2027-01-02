<#
.SYNOPSIS
Installs the oof toolchain from this checkout on Windows: the compiler `oofc`, the build tool `poof` and the VS Code
extension. Run it again after `git pull` to update.

.EXAMPLE
powershell -ExecutionPolicy Bypass -File oof\tools\install\install.ps1

.PARAMETER NoVSCode
Installs the compiler and poof only.

.PARAMETER Yes
Installs missing prerequisites (clang, Rust) without asking.
#>
[CmdletBinding()]
param([switch]$NoVSCode, [switch]$Yes)

$ErrorActionPreference = 'Stop'
$ProgressPreference = 'SilentlyContinue' # Windows PowerShell downloads very slowly while it draws a progress bar

$Root = (Resolve-Path (Join-Path $PSScriptRoot '../..')).Path
# where cargo installs programs
$Bin = Join-Path $(if ($env:CARGO_HOME) { $env:CARGO_HOME } else { Join-Path $env:USERPROFILE '.cargo' }) 'bin'
$OofHome = Join-Path $env:LOCALAPPDATA 'oof'

# the solver the compiler proves conditions with; the release of the z3 project and its checksum
$Z3Version = '4.16.0'
$Z3Sha256 = 'de4d813e47202394a093547dbdb5699ee076529aa853463e007539775cd7e836'
# clang with the libraries of Windows, as one package; the Visual Studio build tools are not needed
$ClangPackage = 'MartinStorsjo.LLVM-MinGW.UCRT'
$RustToolchain = 'stable-x86_64-pc-windows-gnu'

function Step($text) { Write-Host "`n==> $text" -ForegroundColor Blue }
function Fail($text) { Write-Host "error: $text" -ForegroundColor Red; exit 1 }
function Test-Program($name) { [bool](Get-Command $name -CommandType Application -ErrorAction SilentlyContinue) }

# Runs a program and stops the installation if it fails.
function Invoke-Program($program, [string[]]$arguments) {
    & $program @arguments
    if ($LASTEXITCODE -ne 0) { Fail "``$program $arguments`` failed with exit code $LASTEXITCODE (see above)" }
}

# Takes over what an installer added to the PATH since this window was opened.
function Update-Path {
    $saved = 'Machine', 'User' | ForEach-Object { [Environment]::GetEnvironmentVariable('Path', $_) }
    $env:Path = (@($env:Path) + $saved + $Bin | Where-Object { $_ }) -join ';'
}

function Confirm-Install($what) {
    if ($Yes) { return $true }
    (Read-Host "$what is not installed. Install it now? [y/N]") -match '^(y|yes)$'
}

# --- prerequisites ---------------------------------------------------------------------------------------------
Step 'checking prerequisites'
if (-not [Environment]::Is64BitOperatingSystem) { Fail 'oof needs a 64-bit Windows' }
Update-Path

$clang = if ($env:OOFC_CLANG) { $env:OOFC_CLANG } else { 'clang' }
if (-not (Test-Program $clang)) {
    if (-not (Test-Program 'winget')) {
        Fail 'clang was not found. Install LLVM-MinGW (https://github.com/mstorsjo/llvm-mingw/releases, the file ending in ucrt-x86_64.zip) and add its folder `bin` to the PATH.'
    }
    if (-not (Confirm-Install 'clang')) { Fail "clang is required: winget install $ClangPackage" }
    Invoke-Program 'winget' @('install', '--exact', '--id', $ClangPackage, '--accept-source-agreements', '--accept-package-agreements')
    Update-Path
    if (-not (Test-Program $clang)) { Fail 'clang was installed but is not in the PATH yet: open a new terminal and run this script again' }
}
Write-Host "clang: $(& $clang --version | Select-Object -First 1)"

$Temporary = Join-Path ([IO.Path]::GetTempPath()) "oof-install-$PID"
New-Item -ItemType Directory -Force $Temporary | Out-Null
# clang alone is not enough: the installer of the LLVM project comes without the libraries that programs are linked with
try {
    $probe = Join-Path $Temporary 'probe.c'
    [IO.File]::WriteAllText($probe, "#include <windows.h>`nint main(void) { return GetVersion() == 0; }`n")
    & $clang '--target=x86_64-w64-mingw32' $probe -o (Join-Path $Temporary 'probe.exe')
    if ($LASTEXITCODE -ne 0) {
        Fail "this clang cannot build programs: it lacks the MinGW-w64 libraries. Install the package that has them (winget install $ClangPackage) and set OOFC_CLANG to its clang.exe, or put it first in the PATH."
    }
} finally {
    Remove-Item $Temporary -Recurse -Force
}

# Windows does not replace a program that runs: the editor runs `oofc` as its language server
$running = @(Get-Process 'oofc', 'poof' -ErrorAction SilentlyContinue | Where-Object { $_.Path -and (Split-Path $_.Path) -eq $Bin })
if ($running) {
    Fail "$(($running.ProcessName | Sort-Object -Unique) -join ' and ') is running, so it cannot be replaced. Close VS Code and other programs that use it, and run this script again."
}

if (-not (Test-Program 'rustup')) {
    if (-not (Confirm-Install 'Rust')) { Fail 'Rust is required: https://rustup.rs' }
    $setup = Join-Path ([IO.Path]::GetTempPath()) 'rustup-init.exe'
    Invoke-WebRequest 'https://static.rust-lang.org/rustup/dist/x86_64-pc-windows-msvc/rustup-init.exe' -OutFile $setup -UseBasicParsing
    Invoke-Program $setup @('-y', '--default-host', 'x86_64-pc-windows-gnu', '--profile', 'minimal')
    Remove-Item $setup
    Update-Path
}
# this toolchain brings its own linker (see RUSTFLAGS); it is installed next to others and does not become the default
Invoke-Program 'rustup' @('toolchain', 'install', $RustToolchain, '--profile', 'minimal', '--no-self-update')
Write-Host "Rust: $(& cargo "+$RustToolchain" --version)"

# --- z3 --------------------------------------------------------------------------------------------------------
Step "z3 $Z3Version"
$z3 = Join-Path $OofHome "z3-$Z3Version-x64-win"
$z3Bin = Join-Path $z3 'bin'
if (-not (Test-Path (Join-Path $z3Bin 'libz3.dll'))) {
    New-Item -ItemType Directory -Force $OofHome | Out-Null
    $archive = Join-Path $OofHome 'z3.zip'
    Invoke-WebRequest "https://github.com/Z3Prover/z3/releases/download/z3-$Z3Version/z3-$Z3Version-x64-win.zip" -OutFile $archive -UseBasicParsing
    if ((Get-FileHash $archive -Algorithm SHA256).Hash -ne $Z3Sha256) {
        Remove-Item $archive
        Fail 'the downloaded z3 does not have the expected checksum; nothing of it was installed'
    }
    # unpacked elsewhere first: an interrupted run leaves no half of it in the final folder
    $unpacked = Join-Path $OofHome 'z3-unpacked'
    if (Test-Path $unpacked) { Remove-Item $unpacked -Recurse -Force }
    Expand-Archive $archive -DestinationPath $unpacked
    if (Test-Path $z3) { Remove-Item $z3 -Recurse -Force }
    Move-Item (Join-Path $unpacked (Split-Path $z3 -Leaf)) $z3
    Remove-Item $archive, $unpacked -Recurse -Force
}
Write-Host "z3: $z3Bin"

# --- compiler and poof -----------------------------------------------------------------------------------------
$env:Z3_LIBRARY_PATH_OVERRIDE = $z3Bin
# Rust prefers a `x86_64-w64-mingw32-gcc` in the PATH to its own linker. The one of LLVM-MinGW is clang and lacks the
# libraries of GCC that this toolchain links (libgcc, libgcc_eh), so Rust is told to use its own.
$env:RUSTFLAGS = "$env:RUSTFLAGS -C link-self-contained=yes".Trim()
foreach ($tool in @(@('oofc', 'compiler'), @('poof', 'tools\poof'))) {
    Step "building and installing $($tool[0])"
    Invoke-Program 'cargo' @("+$RustToolchain", 'install', '--locked', '--force', '--path', (Join-Path $Root $tool[1]))
}
# the programs find the solver, and the C++ library it needs, in their own folder
foreach ($library in 'libz3.dll', 'msvcp140.dll', 'vcruntime140.dll', 'vcruntime140_1.dll') {
    Copy-Item (Join-Path $z3Bin $library) $Bin -Force
}
$oofc = Join-Path $Bin 'oofc.exe'

# --- smoke test ------------------------------------------------------------------------------------------------
Step 'smoke test: compile and run a program'
New-Item -ItemType Directory -Force $Temporary | Out-Null
try {
    $source = Join-Path $Temporary 'hello.oof'
    # without a byte order mark, which `Set-Content -Encoding utf8` writes in Windows PowerShell
    [IO.File]::WriteAllText($source, @'
use std.io

u8 main() {
    io::println(f"hello from oof, {6 * 7}")
    0
}
'@)
    $program = Join-Path $Temporary 'hello.exe'
    Invoke-Program $oofc @('build', $source, '-o', $program)
    Invoke-Program $program @()

    # --- VS Code extension -------------------------------------------------------------------------------------
    if (-not $NoVSCode) {
        Step 'building the VS Code extension'
        if (-not (Test-Program 'code')) {
            Write-Host "VS Code's command ``code`` was not found; skipping the extension. Install VS Code and run this script again."
        } elseif (-not (Test-Program 'npm')) {
            Write-Host 'npm (Node.js) was not found; skipping the extension. Install it (winget install OpenJS.NodeJS.LTS) and run this script again.'
        } else {
            $package = Join-Path $Temporary 'oof.vsix'
            Push-Location (Join-Path $Root 'tools\vsc-extension')
            try {
                # the variants ending in .cmd: PowerShell may not be allowed to run the scripts of npm
                Invoke-Program 'npm.cmd' @('install', '--no-audit', '--no-fund')
                # vsce asks whether to go on without a file LICENSE in this folder
                'y' | & npx.cmd --yes '@vscode/vsce@3' package --out $package
                if ($LASTEXITCODE -ne 0) { Fail 'packaging the extension failed (see above)' }
            } finally {
                Pop-Location
            }
            Invoke-Program 'code' @('--install-extension', $package, '--force')
            Write-Host "installed; reload VS Code (Command Palette > 'Developer: Reload Window')."
        }
    }
} finally {
    Remove-Item $Temporary -Recurse -Force
}

Step 'done'
Write-Host "oofc: $oofc"
Write-Host "poof: $(Join-Path $Bin 'poof.exe')   (in a new terminal: poof new hello; cd hello; poof run)"
$saved = 'Machine', 'User' | ForEach-Object { [Environment]::GetEnvironmentVariable('Path', $_) -split ';' }
if (-not ($saved | Where-Object { $_ -and [Environment]::ExpandEnvironmentVariables($_).TrimEnd('\') -eq $Bin })) {
    Write-Host "note: $Bin is not in your PATH yet: add it in the settings of Windows (Edit environment variables for your account)"
}
