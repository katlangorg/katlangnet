import Generated.KatlangKernel

/-! A parent handle denotes one registration in this submission. Nothing
in the mapping depends on the contents of the registered scope. Tokens in
the canonical judgment are natural numbers, so use the exact unsigned
index. There is no cross-submission identity obligation. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel

def Encoding (levels : List graph.HostLevel) : Prop :=
  ∀ j l, levels[j]? = some l →
    (∃ h : Usize, h.val = j ∧ l.token = some h) ∧ l.activation = none

def Registered (s : host.Submission) : Prop := s.arena.levels.val = []

def Maps (s : host.Submission) (g : graph.Graph) : Prop :=
  g.levels.val.length = s.parents.val.length ∧ Encoding g.levels.val

def TokenOf (s : host.Submission) (p : graph.Parent) (token : Nat) : Prop :=
  p.val < s.parents.val.length ∧ token = p.val

def Misplaced (g : graph.Graph) (p : graph.Parent) : Prop :=
  ∃ l, g.levels.val[p.val]? = some l ∧ l.token.isSome = true ∧ l.activation.isSome = true

end RustM4.Host
