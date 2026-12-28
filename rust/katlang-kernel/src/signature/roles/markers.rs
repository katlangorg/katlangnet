//! Position-sensitive arguments after a [marked reference][law]. A lifted
//! reference to a declaration with an output marker spreads, and a spread
//! hides the positions after it. A reference that only selection can lift
//! is reportable once the role of a later slot depends on it.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#declaration-level-output-spreading

use super::potential::Potential;
use super::{
    Facts, Graph, Instance, Map, Meter, Miss, Node, Pending, References, Role, Route, Rows, Scopes,
    Selection, Slots, Term, bare, position, requires, slots,
};

#[derive(Clone, Copy)]
enum Lift {
    Read,
    Call,
    /// A read before selection, and possibly a call after it.
    Selected,
}

impl Selection {
    fn static_lift(&self, arena: &Graph, paths: &Potential, n: Node) -> Lift {
        let usage = self.system.usage(n);
        let Some(id) = usage.callee else {
            return Lift::Read;
        };
        if let Some(ps) = self.early(id)
            && requires(arena, ps)
        {
            if usage.blocked {
                return Lift::Read;
            }
            return Lift::Call;
        }
        if let Some(k) = self.peer(id)
            && paths.possible(k)
        {
            return Lift::Selected;
        }
        Lift::Read
    }
}

/// The arguments of one call. The index is that of the first one.
#[derive(Clone, Copy)]
struct Supply {
    kind: Slots,
    receiver: Option<Node>,
    args: Rows,
    index: usize,
}

struct Cursor {
    kind: Slots,
    waiting: Pending<Node>,
}

impl Cursor {
    /// Whether the positions after the receiver are known. A receiver
    /// that is written as a call does not spread.
    fn receiver(&mut self, arena: &Graph, choices: &Selection, paths: &Potential, n: Node) -> bool {
        let term = arena.expr(n).term;
        if matches!(term, Term::Spread(..)) {
            return false;
        }
        if bare(term) && choices.system.usage(n).marker.is_some() && position(self.kind, 0, true) {
            match choices.static_lift(arena, paths, n) {
                Lift::Call => return false,
                Lift::Selected => self.waiting.push(n),
                Lift::Read => {}
            }
        }
        true
    }

    fn slot(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        choices: &mut Selection,
        paths: &Potential,
        n: Node,
        i: usize,
    ) -> bool {
        let usage = choices.system.usage(n);
        let term = arena.expr(n).term;
        if matches!(term, Term::Spread(..)) {
            return false;
        }
        if refs.marked_call(arena, n) {
            return usage.marker.is_none();
        }
        if !position(self.kind, i, true) {
            return true;
        }
        let lift = choices.static_lift(arena, paths, n);
        if matches!(lift, Lift::Read) {
            return true;
        }
        while let Some(&first) = self.waiting.pop() {
            choices.system.at(first).spread_requires_call = true;
        }
        if usage.marker.is_some() {
            if matches!(lift, Lift::Call) {
                return false;
            }
            self.waiting.push(n);
        }
        true
    }

    fn scan(
        &mut self,
        arena: &Graph,
        refs: References<'_>,
        choices: &mut Selection,
        paths: &Potential,
        supply: Supply,
    ) {
        if let Some(n) = supply.receiver
            && !self.receiver(arena, choices, paths, n)
        {
            return;
        }
        let mut index = supply.index;
        let mut known = true;
        for &n in arena.bundle_items(supply.args) {
            if known {
                known = self.slot(arena, refs, choices, paths, n, index);
                index = index.saturating_add(1);
            }
        }
    }
}

/// An edge whose miss a link decides is a call of its fallback once that
/// link was selected as a calculation.
fn extension(
    arena: &Graph,
    choices: &Selection,
    n: Node,
    receiver: Node,
    supply: Supply,
) -> Option<Supply> {
    let usage = choices.system.usage(n);
    if usage.decisive
        && let Some(k) = usage.miss_guard
        && choices.value(Role::Guarded(k))
        && !matches!(arena.expr(receiver).term, Term::Spread(..))
    {
        return Some(supply);
    }
    None
}

fn edge(arena: &Graph, refs: References<'_>, choices: &Selection, n: Node) -> Option<Supply> {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "every other form supplies no argument"
    )]
    match arena.expr(n).term {
        Term::Call(f, args) => Some(Supply {
            kind: slots(arena, refs.callable(arena, f)),
            receiver: None,
            args,
            index: 0,
        }),
        Term::Dot {
            receiver,
            fallback,
            arguments: Some(args),
            ..
        } => match refs.route(n) {
            Route::Extension(Miss::Always) => Some(Supply {
                kind: slots(arena, refs.callable(arena, fallback)),
                receiver: Some(receiver),
                args,
                index: 1,
            }),
            Route::Extension(Miss::May) => {
                let supply = Supply {
                    kind: slots(arena, refs.callable(arena, fallback)),
                    receiver: None,
                    args,
                    index: 1,
                };
                extension(arena, choices, n, receiver, supply)
            }
            Route::Declared(_) => Some(Supply {
                kind: slots(arena, refs.callable(arena, n)),
                receiver: None,
                args,
                index: 0,
            }),
            Route::Pending | Route::BranchOnly(_) | Route::Failure | Route::Intrinsic(..) => None,
        },
        _ => None,
    }
}

impl Selection {
    fn sensitive(&mut self, arena: &Graph, refs: References<'_>, paths: &Potential, n: Node) {
        if let Some(supply) = edge(arena, refs, self, n)
            && matches!(supply.kind, Slots::Loop | Slots::Callback)
        {
            let mut cursor = Cursor {
                kind: supply.kind,
                waiting: Pending::new(),
            };
            cursor.scan(arena, refs, self, paths, supply);
        }
    }

    /// Runs after selection. Only then are the lists of other units and
    /// the gate of a closed body known.
    pub(in crate::signature) fn marked(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        meter: &mut Meter,
    ) {
        let uses = scopes.fresh();
        if !facts.spreads || !meter.spend(uses) {
            return;
        }
        let paths = Potential::new(arena, self, scopes, facts, map, meter);
        let mut i = 0usize;
        while let Some(&id) = self.system.order.get(i) {
            if !self.refused(scopes.level(id).region) {
                self.sensitive_body(arena, scopes, facts, map, &paths, id);
            }
            i = i.saturating_add(1);
        }
    }

    fn sensitive_body(
        &mut self,
        arena: &Graph,
        scopes: &Scopes,
        facts: &Facts,
        map: &Map,
        paths: &Potential,
        id: Instance,
    ) {
        let refs = References { scopes, facts, map };
        let mut j = 0usize;
        while let Some(order) = self.system.rows.get(id.0) {
            if let Some(&n) = order.get(j) {
                self.sensitive(arena, refs, paths, n);
                j = j.saturating_add(1);
            } else {
                return;
            }
        }
    }
}
