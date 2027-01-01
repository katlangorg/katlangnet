import Proofs.M4.SourceScheduledReadingsSignQueue

/-! The agreement of several providers. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2
open Access Access.Root

sign_fun structure.opens.Facts.offered (self arena scopes id «name» log) with (self scopes log)
  [structure.solve.Changes.reserve]

sign_fun structure.agreement.Set.offered (self arena scopes facts «name» log) with (scopes facts
  log) [structure.solve.Changes.reserve]

sign_fun structure.agreement.Cover.offered (self arena scopes facts level «name» log) with (scopes
  facts log) [structure.opens.Facts.offered,structure.agreement.Set.offered]

sign_loop structure.agreement.Cover.uncertain_loop (owner self arena scopes facts id «name» log
  result) fixed (self arena scopes id) over (owner facts «name» log result) with (scopes facts
  log) [structure.solve.Changes.wait,structure.agreement.Cover.offered]

sign_fun structure.agreement.Cover.uncertain (self arena scopes facts id «name» log) with (scopes
  facts log) [structure.agreement.Cover.uncertain_loop]

sign_fun structure.agreement.Cover.head (self arena scopes facts «at» path log) with (scopes facts
  log) [structure.agreement.Cover.uncertain]

sign_loop structure.agreement.Cover.expand_loop (iter self scopes facts path log result) fixed (self
  scopes facts path) over (iter log result) with (scopes facts log) [structure.solve.Changes.wait,
  structure.solve.Changes.reserve]

sign_fun structure.agreement.Cover.expand (self scopes facts targets path log) with (scopes facts
  log) [structure.agreement.Cover.expand_loop]

sign_loop structure.agreement.Cover.reach_loop1 (edges self arena scopes facts path log result)
  fixed (self arena scopes facts path) over (edges log result) with (scopes facts log)
  [structure.agreement.Cover.expand]

sign_fun structure.agreement.Cover.reach (self arena scopes facts «at» path log) with (scopes
  facts log) [structure.agreement.Cover.head,structure.agreement.Cover.reach_loop1]

sign_fun structure.agreement.Cover.edge (self arena scopes facts id n log) with (scopes facts log)
  [structure.agreement.Cover.expand,structure.agreement.Cover.reach]

sign_fun structure.agreement.Cover.exclude_open (self arena scopes facts «at» «name» log) with
  (scopes facts log) [structure.agreement.Cover.offered]

sign_loop structure.agreement.Cover.rule_out_loop (current self arena scopes facts «name» log
  changed) fixed (self arena scopes «name») over (current facts log changed) with (scopes facts
  log) [structure.agreement.Cover.exclude_open]

sign_fun structure.agreement.Cover.rule_out (self arena scopes facts id «name» log) with (scopes
  facts log) [structure.agreement.Cover.rule_out_loop]

sign_loop structure.agreement.Cover.apply_loop (self arena scopes facts id meter formation improved
  i) fixed (self arena scopes id formation) over (facts meter improved i) with (scopes facts)
  [structure.solve.Changes.new,structure.agreement.Cover.edge,
  structure.agreement.Cover.rule_out_loop,structure.agreement.Cover.rule_out]

sign_fun structure.agreement.Cover.apply (self arena scopes facts id meter formation) with (scopes
  facts) [structure.agreement.Cover.apply_loop]

sign_fun structure.agreement.Cover.options (self arena scopes facts id path log) with (scopes facts
  log) [structure.agreement.Cover.expand,structure.agreement.Cover.reach]

sign_loop structure.agreement.Cover.openings_loop (iter self arena scopes facts id log out) fixed
  (self arena scopes facts id) over (iter log out) with (scopes facts log)
  [structure.agreement.Cover.expand,structure.agreement.Cover.reach]

sign_fun structure.agreement.Cover.openings (self arena scopes facts id log) with (scopes facts log)
  [structure.agreement.Cover.openings_loop]

sign_fun structure.agreement.Cover.refine (self arena scopes facts id log) with (scopes facts log)
  [structure.agreement.Cover.options,structure.agreement.Cover.openings]

sign_loop structure.agreement.observe_loop1 (iter arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 facts
  meter formation cover changed) fixed (arena v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 formation cover)
  over (iter facts meter changed) with (v facts) [structure.agreement.Cover.apply_loop,
  structure.agreement.Cover.apply]

sign_fun structure.agreement.observe (arena scopes facts meter formation) with (scopes facts)
  [structure.agreement.observe_loop1]

end RustM4.Configured.SourceScheduledReadings
