# estd.tui

*Preview* (D233). Terminal user interfaces: full-screen programs and games that draw into the terminal and react to
keys. Modelled on [ratatui](https://ratatui.rs) (immediate drawing into a buffer of cells, written to the terminal
as a diff) with the ease of use of notcurses (the terminal is always restored, also after a panic).

```oof
use estd.tui                    // tui::Terminal, tui::Style, ... (the module re-exports the types below)
use estd.tui::{ Color, Event, Frame, Key, Rect, Style, Terminal }
```

How a program uses it:

1. `Terminal::open()` switches the terminal to the alternate screen and raw mode and hides the cursor. Dropping
   the terminal undoes all of it; so do the exit of the program, a panic (whose message then appears on the normal
   screen) and a terminating signal ([`std.term`](term.md)).
2. Each frame starts blank: `mut f := term.frame()`, draw everything into it, `term.draw(f)`. The terminal compares
   the frame with the previous one and writes only the cells that changed, so drawing everything every frame is
   cheap.
3. `term.poll(timeout)` waits at most `timeout` for a key or a change of size and returns `?Event`: the heartbeat
   of a game loop.

```oof
use estd.tui::{ Color, Key, Style, Terminal }
use std.io
use std.time::{ Duration }

u8 main() {
    mut term := Terminal::open() catch e {
        io::println(f"not a terminal ({e}): nothing to show")
        return 0
    }
    mut u32 ticks = 0
    loop {
        mut f := term.frame()
        discard f.print(2, 1, f"ticks: {ticks}, q quits", Style().fg(Color::Green).bold())
        term.draw(f)
        ticks += 1
        ev := term.poll(Duration::from_millis(100)) else continue
        if ev.is(Key::Char('q')) { break }
    }
    0
}
```

```text
not a terminal (NotTerminal): nothing to show
```

The submodules hold the parts; `estd.tui` re-exports their types (`Buffer`, `Cell`, `Rect`, `Widget`, `Event`,
`Key`, `Color`, `Style`, `Align`, `Line`, `Span`, `Constraint`, `Direction`, `Layout`, `Block`, `BorderType`,
`Gauge`, `List`, `Paragraph`, and `ConsoleErr` of `std.term`):

| Module | Contents |
|---|---|
| `estd.tui` | `Terminal`, `Frame` |
| `estd.tui.style` | `Color`, `Style` and the attribute bits |
| `estd.tui.buffer` | `Rect`, `Cell`, `Buffer`, the `Widget` trait |
| `estd.tui.text` | `Span`, `Line`, `Align`: styled text |
| `estd.tui.layout` | `Layout`, `Constraint`, `Direction`: splitting rectangles |
| `estd.tui.widgets` | `Block`, `Paragraph`, `List`, `Gauge` |
| `estd.tui.event` | `Key`, `Event`, the modifier bits and the input parser |
| `estd.tui.render` | the escape sequences that turn buffers into terminal output |
| `estd.tui.unicode` | how many cells a character takes, UTF-8 decoding and encoding |

**Limits** (later versions): one code point per cell, so grapheme clusters of several code points (flags, emoji
with skin tones) are not drawn correctly; wide characters (East Asian, emoji) take two cells, combining marks are
not drawn. No mouse, no bracketed paste, no layers. The escape sequences are those every terminal emulator in use
understands (xterm, VTE, kitty, iTerm2, Windows Terminal, the Linux console); capabilities are not queried.

## A game: snake

The repository has a complete snake game in about 200 lines, `compiler/examples/estd/snake.oof`
(`oofc build snake.oof -o snake && ./snake`): arrow keys steer, the snake grows when it eats, p pauses, q quits.
Its main loop shows the pattern of a game: draw the state, then wait for a key at most until the next step is due.

```oof
    mut term := Terminal::open() catch e {
        io::eprintln(f"snake needs a terminal ({e})")
        return 1
    }
    w, h := board_size(term.area())
    mut game := Game::start(w, h, Rng::from_entropy())
    mut next_step := Instant::now()
    loop {
        mut f := term.frame()
        game.draw(&mut f)                     // the board, the snake, the food, the score
        term.draw(f)                          // writes only the cells that changed
        wait := game.tick().minus(next_step.elapsed())
        if some(e) = term.poll(wait) {        // a key before the step is due
            if !game.on_key(e) { break }
            continue
        }
        next_step = Instant::now()
        if game.phase == Phase::Running { game.step() }
    }
```

Drawing a cell of the board is two columns of full blocks (cells are about twice as high as wide):

```oof
u0 draw_cell(&mut Frame f, Rect inner, Pos p, Style s) {
    x := inner.x +| (p.x * 2) as u16
    y := inner.y +| p.y as u16
    f.set(x, y, 0x2588u32, s)
    f.set(x +| 1, y, 0x2588u32, s)
}
```

and the keys are matched as events:

```oof
        match e {
            Key(Up, _) | Key(Char('w'), _) => this.steer(Heading::Up),
            Key(Down, _) | Key(Char('s'), _) => this.steer(Heading::Down),
            Key(Left, _) | Key(Char('a'), _) => this.steer(Heading::Left),
            Key(Right, _) | Key(Char('d'), _) => this.steer(Heading::Right),
            Key(Char('p'), _) | Key(Char(' '), _) => this.phase = toggle_pause(this.phase),
            _ => {}
        }
```

The whole game compiles without a single runtime check.

## `Terminal`

```oof
pub struct Terminal(..)
```

The terminal, set up for a full-screen program. Only one can be open at a time.

| Method | Description |
|---|---|
| `pub Terminal open() !ConsoleErr` | Sets up the terminal: raw mode, alternate screen, hidden cursor. `NotTerminal` if the program does not run in one (its output goes to a file or a pipe), `Busy` if a terminal is open already. |
| `pub Rect .area()` | The area of the screen, `Rect(0, 0, columns, rows)` (80 × 24 if the terminal does not tell). |
| `pub Frame mut.frame()` | A blank frame as large as the screen. |
| `pub u0 mut.draw(Frame f)` | Makes the screen show `f`: writes the cells that differ from the frame drawn before (all after a change of size or `redraw_all`). Panics if the terminal cannot be written to (rare). |
| `pub u0 mut.try_draw(Frame f) !ConsoleErr` | Like `draw`, but returns the error. |
| `pub u0 mut.redraw_all()` | Makes the next `draw` write every cell. |
| `pub ?Event mut.poll(Duration timeout)` | The next input event, waiting at most `timeout`; `none` if nothing happened in time. A zero duration only looks. Panics if the input cannot be read (rare). |
| `pub ?Event mut.try_poll(Duration timeout) !ConsoleErr` | Like `poll`, but returns the error. |
| `pub Event mut.read()` | The next input event, waiting as long as it takes. |

## `Frame`

```oof
pub struct Frame(..)
```

One picture to draw: a buffer of blank cells as large as the terminal, from `term.frame()`, or of any size for
drawing off screen and in tests. Everything drawn outside of its area is cut off.

| Method | Description |
|---|---|
| `pub Self init(Rect area)` | A blank frame covering `area`: `Frame(Rect(0, 0, 20, 5))`. |
| `pub Rect .area()` | The whole area of the frame. |
| `pub u0 mut.set(u16 x, u16 y, char c, Style s)` | Draws the ASCII character `c` at column `x`, row `y` (0-based from the top left). |
| `pub u0 mut.set(u16 x, u16 y, u32 code, Style s)` | Draws the character with the code point `code` (`0x2588` is a full block); a wide character takes two cells. |
| `pub u16 mut.print(u16 x, u16 y, []char str, Style s)` | Draws UTF-8 text to the right, cut off at the edges; returns the column after it. |
| `pub u0 mut.fill(Rect r, char c, Style s)` | Fills `r` with `c`: `f.fill(f.area(), ' ', Style().bg(Color::Blue))` paints the background. |
| `pub u0 mut.render[W: Widget](&W w, Rect area)` | Draws the widget `w` into `area`. |
| `pub u0 mut.set_cursor(u16 x, u16 y)` | Shows the cursor there after the frame is drawn; without a call it stays hidden. |
| `pub &mut Buffer mut.buffer()` | The buffer of the frame. |
| `pub [char] .to_text()` | What the frame shows as text, one line per row: for tests. |

## Styles: `Color`, `Style` (`estd.tui.style`)

```oof
@copy
@impl(Eq, Fmt)
pub enum Color( Reset, Black, Red, Green, Yellow, Blue, Magenta, Cyan, Gray, DarkGray, LightRed, LightGreen,
                LightYellow, LightBlue, LightMagenta, LightCyan, White, Indexed(u8 n), Rgb(u8 r, u8 g, u8 b) )

@copy
@impl(Eq, Fmt)
pub struct Style(pub Color fg, pub Color bg, pub u8 attrs)
```

A colour is the terminal's default (`Reset`), one of the 16 named colours (whose shades the terminal chooses), one
of the 256 of the xterm palette (`Indexed(n)`), or a true colour (`Rgb(r, g, b)`). A style is a foreground, a
background and attribute bits: `BOLD`, `DIM`, `ITALIC`, `UNDERLINED`, `BLINK`, `REVERSED`, `CROSSED_OUT` (`pub u8`
constants of `estd.tui.style`, combined with `|`). `Style()` is the default look; the methods return changed copies,
so a style is built in one expression: `Style().fg(Color::Green).bg(Color::Black).bold()`.

| Method | Description |
|---|---|
| `pub Self init()` | The default look: the terminal's colours, no attributes. |
| `pub Style .fg(Color c)`, `pub Style .bg(Color c)` | With the foreground or background colour `c`. |
| `pub Style .with(u8 attrs)`, `pub Style .without(u8 attrs)` | With the attribute bits added or removed. |
| `pub Style .bold()`, `.dim()`, `.italic()`, `.underlined()`, `.reversed()` | With one attribute added. |
| `pub u1 .has(u8 attrs)` | Whether all of the attributes are set. |
| `pub Style .patch(Style other)` | `other` drawn over this style: its colours where they are not `Reset`, and the attributes of both. |

## Cells and buffers: `Rect`, `Cell`, `Buffer`, `Widget` (`estd.tui.buffer`)

```oof
@copy
@impl(Eq, Fmt)
pub struct Rect(pub u16 x, pub u16 y, pub u16 w, pub u16 h)
```

A rectangle of the screen in cells: its top left corner (column `x`, row `y`, 0-based) and its width and height.
The arithmetic saturates, so no method fails.

| Method | Description |
|---|---|
| `pub u16 .right()`, `pub u16 .bottom()` | The column right of it, the row below it. |
| `pub usize .area()` | The number of cells. |
| `pub u1 .is_empty()` | Whether it has no cells. |
| `pub u1 .contains(u16 x, u16 y)` | Whether the cell lies inside. |
| `pub Rect .inner(u16 margin)` | Shrunk by `margin` on every side. |
| `pub Rect .shrink(u16 dx, u16 dy)` | Shrunk by `dx` left and right and `dy` at the top and bottom. |
| `pub Rect .intersect(Rect other)` | The part that also lies in `other`. |
| `pub Rect .centered(u16 w, u16 h)` | A rectangle of that size in the middle (cut to fit). |
| `pub Rect .row(u16 i)` | Its row `i` as a rectangle of height 1. |

```oof
@copy
@impl(Eq, Fmt)
pub struct Cell(pub u32 ch, pub Style style)
```

One cell: a code point and its style. `pub Cell blank()` is a space in the default style; the cell right of a wide
character holds the code point 0 (`pub u1 .is_covered()`).

```oof
pub trait Widget {
    u0 .render(Rect area, &mut Buffer buf)
}
```

Something that draws itself into a rectangle of a buffer. The program's own types implement it to be drawn with
`f.render(&w, area)`.

```oof
pub struct Buffer(..)
```

A rectangle of cells to draw into. Drawing outside of its area is cut off silently, so widgets need no bounds checks
of their own.

| Method | Description |
|---|---|
| `pub Self init(Rect area)` | Blank cells covering `area`: `Buffer(Rect(0, 0, 10, 2))`. |
| `pub Rect .area()` | The rectangle it covers. |
| `pub u0 mut.reset(Rect area)` | Covers `area` with blank cells, reusing the memory. |
| `pub u0 mut.clear()` | Makes every cell blank. |
| `pub ?Cell .get(u16 x, u16 y)` | The cell there; `none` outside. |
| `pub u16 mut.set(u16 x, u16 y, u32 ch, Style s)` | Draws a code point; returns the cells it took (0 outside, for a character that is not drawn, and for a wide character that does not fit at the right edge). A wide character partly overwritten is replaced by blanks. |
| `pub u16 mut.print(u16 x, u16 y, []char text, Style s)` | Draws UTF-8 text to the right; returns the column after the last character that fits. Line breaks are not interpreted. |
| `pub u16 mut.print_within(u16 x, u16 y, []char text, Style s, u16 limit)` | Like `print`, cut off before the column `limit`. |
| `pub u0 mut.fill(Rect r, u32 ch, Style s)` | Fills `r` with a code point. |
| `pub u0 mut.set_style(Rect r, Style s)` | Patches the style of every cell of `r` with `s`; the characters stay. |
| `pub u0 mut.render[W: Widget](&W w, Rect area)` | Draws a widget. |
| `pub [char] .line(u16 y)` | The characters of a row as text. |
| `pub [char] .to_text()` | All rows as text, each followed by a line break. |

A frame drawn off screen shows what the program would see:

```oof
use estd.tui::{ Color, Frame, Rect, Style }
use std.io

u8 main() {
    mut f := Frame(Rect(0, 0, 14, 3))
    f.fill(f.area().row(0), '-', Style())
    discard f.print(1, 1, "score: 42", Style().fg(Color::Yellow))
    f.set(12, 1, 0x65e5u32, Style())
    io::print(f.to_text())
    0
}
```

```text
--------------
 score: 42  日
              
```

## Styled text: `Span`, `Line`, `Align` (`estd.tui.text`)

```oof
@impl(Fmt, Clone)
pub struct Span(pub [char] text, pub Style style)

@impl(Fmt, Clone)
pub struct Line(pub [Span] spans, pub Align align)

@copy
@impl(Eq)
pub enum Align( Left, Center, Right )
```

A span is UTF-8 text in one style, a line a row of spans with an alignment. A string converts to a line where a
`Line` is expected (`List(["new game", "quit"])`).

| Item | Description |
|---|---|
| `pub Self init([]char text)`, `pub Self init([]char text, Style s)` | A span, in the default style or in `s`. |
| `pub usize .width()` | The cells a span or a line takes. |
| `pub Self init()` | An empty line, aligned left. |
| `@implicit pub Self init([]char text)` | A line of one span in the default style. |
| `pub Line styled([]char text, Style s)` | A line of one span in style `s`. |
| `pub Line with_align(Self self, Align a)` | The line with another alignment: `Line("paused")->with_align(Align::Center)`. |
| `pub u0 mut.push([]char text, Style s)` | Appends a span. |
| `pub [char] .text()` | The line as plain text. |
| `pub u0 .render_row(&mut Buffer buf, Rect row, Style base)` | Draws the line into the first row of `row`, aligned, each span's style patched over `base`. |

## Layout: `Layout`, `Constraint`, `Direction` (`estd.tui.layout`)

```oof
@copy
@impl(Eq, Fmt)
pub enum Constraint( Length(u16 n), Percent(u16 p), Fill(u16 weight), Min(u16 n) )

@copy
@impl(Eq)
pub enum Direction( Vertical, Horizontal )

@impl(Fmt)
pub struct Layout(pub Direction direction, pub [Constraint] parts, pub u16 margin, pub u16 spacing)
```

A layout divides a rectangle into parts along one direction, one per constraint, with `margin` cells free around
them and `spacing` cells between two of them. The constraints are met in a fixed order, without a solver: first the
fixed sizes (`Length(n)`, and the `n` of `Min(n)`), then the percentages (`Percent(p)` of the space), then the free
space goes to the `Fill(weight)` parts by weight (and to each `Min` part as if it were `Fill(1)`). When the space
does not suffice, the parts that come first in that order keep their size and the later ones shrink, down to 0.

| Method | Description |
|---|---|
| `pub Layout vertical([Constraint] parts)` | Parts stacked from top to bottom. |
| `pub Layout horizontal([Constraint] parts)` | Parts from left to right. |
| `pub Layout margin(Self self, u16 m)`, `pub Layout spacing(Self self, u16 s)` | With a margin or spacing: `Layout::vertical(..)->margin(1)`. |
| `pub [Rect] .split(Rect area)` | The rectangles of the parts, in order. |
| `pub (Rect, Rect) .split2(Rect area)`, `pub (Rect, Rect, Rect) .split3(Rect area)` | The first two or three parts, to unpack: `top, rest := layout.split2(area)` (empty rectangles for missing parts). |

## Widgets: `Block`, `Paragraph`, `List`, `Gauge` (`estd.tui.widgets`)

A widget is a value that draws itself into a rectangle (`Widget`): build it, set its public fields, draw it with
`f.render(&w, area)`. Nothing is kept between frames: the program keeps its state (the selected item, the
progress) and builds the widgets from it every frame.

```oof
@impl(Fmt)
pub struct Block(pub [char] title, pub BorderType kind, pub Style style, pub Style border_style, pub Align title_align)

@copy
@impl(Eq)
pub enum BorderType( Plain, Rounded, Double, Thick, Hidden )
```

A border around an area with a title in its top edge. `pub Self init()` has no title, `pub Self init([]char
title)` the title at the left; the border is `Plain` (`┌─┐`), `Rounded` (`╭─╮`), `Double` (`╔═╗`), `Thick` (`┏━┓`)
or `Hidden` (only the title, in the first row). `pub Rect .inner(Rect area)` is the area inside, for the content.

```oof
@impl(Fmt)
pub struct Paragraph(pub [Line] lines, pub Style style, pub u1 wrap, pub u16 scroll)
```

Lines of styled text. Without `wrap` a line longer than the area is cut off; with `wrap` it is broken at spaces
(runs of spaces become one, words longer than a row are broken anywhere). `scroll` rows are skipped at the top.

| Method | Description |
|---|---|
| `pub Self init()` | An empty paragraph. |
| `pub Self init([]char content)` | One line per line of `content` (separated by `\n`). |
| `pub u0 mut.push(Line l)` | Appends a line. |
| `pub u0 mut.align(Align a)` | Aligns every line. |
| `pub usize .height(u16 width)` | The rows it takes when drawn `width` cells wide. |

```oof
@impl(Fmt)
pub struct List(pub [Line] items, pub ?usize selected, pub Style style, pub Style highlight, pub [char] marker)
```

Lines with one selected, as in a menu: `pub Self init([Line] items)` selects none and draws the selected one
`reversed` with the marker `"> "`; the others are indented by the marker's width. The list scrolls so that the
selected item is visible: `pub usize .offset(u16 height)` is the first item shown in `height` rows.

```oof
@impl(Fmt)
pub struct Gauge(pub u8 percent, pub [char] label, pub Style style, pub Style filled)
```

A progress bar: `pub Self init(u8 percent)` fills `percent` of its width (in eighths of a cell) in style `filled`,
with `label` in the middle, or the percentage if the label is empty.

A small screen of a game, drawn off screen:

```oof
use estd.tui::{ Align, Block, BorderType, Constraint, Frame, Gauge, Layout, List, Paragraph, Rect }
use std.io

u8 main() {
    mut f := Frame(Rect(0, 0, 24, 9))
    board, side := Layout::horizontal([Constraint::Fill(1), Constraint::Length(10)]).split2(f.area())
    mut b := Block("Snake")
    b.kind = BorderType::Rounded
    f.render(&b, board)
    mut p := Paragraph("Game over\nr: again")
    p.align(Align::Center)
    f.render(&p, b.inner(board).centered(12, 2))
    menu, level := Layout::vertical([Constraint::Fill(1), Constraint::Length(1)]).split2(side)
    mut l := List(["play", "scores", "quit"])
    l.selected = some(0)
    f.render(&l, menu)
    f.render(&Gauge(50), level)
    io::print(f.to_text())
    0
}
```

```text
╭Snake───────╮> play    
│            │  scores  
│            │  quit    
│ Game over  │          
│  r: again  │          
│            │          
│            │          
│            │          
╰────────────╯███50%    
```

## Events: `Key`, `Event` (`estd.tui.event`)

```oof
@copy
@impl(Eq, Fmt)
pub enum Key( Char(char c), Unicode(u32 c), Enter, Esc, Backspace, Tab, BackTab, Up, Down, Left, Right, Home, End,
              PageUp, PageDown, Insert, Delete, F(u8 n) )

@copy
@impl(Eq, Fmt)
pub enum Event( Key(Key key, u8 mods), Resize(u16 cols, u16 rows) )
```

ASCII characters are `Char` (`Char('q')`; Ctrl-C is `Char('c')` with `CTRL`), all others `Unicode` with their code
point. The modifier bits are `SHIFT`, `ALT` and `CTRL` (`pub u8` constants); a shifted letter is simply the capital
letter. `Resize` reports the new size of the terminal.

| Item | Description |
|---|---|
| `pub u1 .is(Key k)` | Whether the event is the key `k` without modifiers: `e.is(Key::Char('q'))`. |
| `pub u1 .is_with(Key k, u8 mods)` | Whether it is `k` with exactly the modifiers `mods`. |
| `pub (?Event, usize) parse([]char input)` | The event at the start of the bytes a terminal sent and how many bytes it takes (at least 1 unless `input` is empty); `none` for a sequence that stands for no key. A lone `ESC` is Escape, `ESC` before a key is Alt with that key. |

A game matches the events it cares about:

```oof
use estd.tui.event
use std.io

u8 main() {
    for input in ["\x1b[A", "q", "\x03", "\x1b[1;5C"] {
        ev, _ := event::parse(input)
        match ev {
            some(Key(Up, _)) => io::println("up"),
            some(Key(Char('q'), 0)) => io::println("quit"),
            some(Key(Char('c'), mods)) if mods == event::CTRL => io::println("ctrl-c"),
            some(e) => io::println(f"other: {e}"),
            none => {}
        }
    }
    0
}
```

```text
up
quit
ctrl-c
other: Key(key: Right, mods: 4)
```

## Output: `estd.tui.render`

The escape sequences that turn buffers into terminal output: `CSI row;col H` moves the cursor, `CSI ... m` sets the
style, the characters follow as UTF-8.

| Item | Description |
|---|---|
| `pub u0 diff(&Buffer prev, &Buffer next, &mut [char] out)` | Appends what changes a screen showing `prev` into one showing `next`: only the cells that differ, a cursor move per run and a style change only where the style changes. Different areas (after a resize) draw all of `next` with `full`. |
| `pub u0 full(&Buffer next, &mut [char] out)` | Appends what clears the screen and draws the cells of `next` that are not blank. |
| `pub u0 push_number(&mut [char] out, u32 n)` | Appends the decimal digits of `n`. |
| `pub []char CSI` | The control sequence introducer `ESC [`. |
| `pub []char ENTER`, `pub []char LEAVE` | Switch to the alternate screen and hide the cursor; the counterpart. |

## Text: `estd.tui.unicode`

| Item | Description |
|---|---|
| `pub u8 width(u32 c)` | The cells the code point takes: 0 for control characters and combining marks, 2 for East Asian wide and fullwidth characters and emoji, 1 for the others. |
| `pub usize text_width([]char s)` | The cells the UTF-8 text takes. |
| `pub (u32, usize) decode([]char s, usize i)` | The code point at byte `i` and its length; `(REPLACEMENT, 1)` for invalid bytes, `(0, 0)` past the end. |
| `pub u0 encode(u32 c, &mut [char] out)` | Appends the UTF-8 encoding. |
| `pub u32 REPLACEMENT` | U+FFFD, for bytes that are not valid UTF-8. |
