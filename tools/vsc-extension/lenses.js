"use strict";

/**
 * Gives every code lens the tooltip the language server sends in its `data`: the protocol has none for lenses, and
 * the client library copies only the title and the arguments of a command.
 *
 * @template {{ command?: { tooltip?: string }, data?: { tooltip?: string } }} Lens
 * @param {Lens[] | null | undefined} lenses
 */
function withTooltips(lenses) {
  for (const lens of lenses ?? []) {
    if (lens.command && lens.data?.tooltip) {
      lens.command.tooltip = lens.data.tooltip;
    }
  }
  return lenses;
}

module.exports = { withTooltips };
