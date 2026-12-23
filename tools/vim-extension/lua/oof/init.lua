--- Starts the oof language server (`oofc lsp`) with Neovim's built-in LSP client.
---
--- Usage: `require("oof").setup({ server_path = "oofc" })`.
local M = {}

--- The options of `setup`, with their defaults.
M.defaults = {
  --- the compiler executable; `vim.g.oof_server_path` overrides the default
  server_path = nil,
  --- extra arguments after `lsp`
  args = {},
  --- files and directories whose nearest ancestor is the workspace root
  root_markers = { ".git" },
  --- where the attributes inferred for a function that it does not declare show: "codelens" (above the function;
  --- `vim.lsp.codelens.run()` on its line writes them), "inlay" (inlay hints before the return type) or "off"
  inferred_attributes = "codelens",
  --- passed to `vim.lsp.start` as `on_attach`, `capabilities`, `settings`, ... (merged into the client config)
  client = {},
}

local options = vim.deepcopy(M.defaults)

--- The executable to start: the option, else `vim.g.oof_server_path`, else `oofc`.
local function server_path()
  return options.server_path or vim.g.oof_server_path or "oofc"
end

--- The workspace root of `bufnr`: the directory of the nearest root marker above the file, else the file's directory.
local function root_dir(bufnr)
  local file = vim.api.nvim_buf_get_name(bufnr)
  local dir = vim.fs.dirname(file)
  local marker = vim.fs.find(options.root_markers, { path = dir, upward = true })[1]
  return marker and vim.fs.dirname(marker) or dir
end

local warned = false

--- Starts the server for `bufnr` (or attaches the buffer to the running one of the same root).
function M.start(bufnr)
  local path = server_path()
  if vim.fn.executable(path) == 0 then
    if not warned then
      warned = true
      vim.notify(("oof: language server not started: `%s` is not executable (set server_path)"):format(path),
        vim.log.levels.WARN)
    end
    return
  end
  local config = vim.tbl_extend("force", {
    name = "oofc",
    cmd = vim.list_extend({ path, "lsp" }, options.args),
    root_dir = root_dir(bufnr),
    init_options = { inferredAttributes = options.inferred_attributes },
  }, options.client)
  vim.lsp.start(config, { bufnr = bufnr })
end

--- Shows the code lenses of `bufnr` and keeps them up to date (the server also asks for a refresh once it has
--- inferred the attributes after an edit).
local function show_code_lenses(bufnr, group)
  local codelens = vim.lsp.codelens
  if type(codelens.enable) == "function" then
    codelens.enable(true, { bufnr = bufnr })
    return
  end
  local refresh = function() codelens.refresh({ bufnr = bufnr }) end
  vim.api.nvim_create_autocmd({ "BufEnter", "InsertLeave", "TextChanged" }, {
    group = group,
    buffer = bufnr,
    callback = refresh,
  })
  refresh()
end

--- Configures the plugin and starts the server for every `oof` buffer, also for those already open.
function M.setup(opts)
  options = vim.tbl_deep_extend("force", vim.deepcopy(M.defaults), opts or {})
  local group = vim.api.nvim_create_augroup("oof_lsp", { clear = true })
  vim.api.nvim_create_autocmd("FileType", {
    group = group,
    pattern = "oof",
    callback = function(args) M.start(args.buf) end,
  })
  vim.api.nvim_create_autocmd("LspAttach", {
    group = group,
    callback = function(args)
      local client = vim.lsp.get_client_by_id(args.data.client_id)
      if client and client.name == "oofc" and options.inferred_attributes == "codelens" then
        show_code_lenses(args.buf, group)
      end
    end,
  })
  for _, bufnr in ipairs(vim.api.nvim_list_bufs()) do
    if vim.api.nvim_buf_is_loaded(bufnr) and vim.bo[bufnr].filetype == "oof" then
      M.start(bufnr)
    end
  end
end

return M
