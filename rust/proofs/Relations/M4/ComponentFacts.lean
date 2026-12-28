import Relations.M4.Halted
import Relations.M4.Pool

/-! A group can be evaluated as soon as its guards are decided and
the groups it reads have been evaluated. While some guards are not
decided, a stored cell is informative only outside the waiting set.
The cell relation quantifies over *all* completions of the partial
assignment, with the readback tied to its equation key. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel KatLang.SignatureCompletion

abbrev Decode := Key → signature.Answer → Fact → Prop
abbrev Ready := graph.Graph → Reading → Prop

inductive Reflects (decode : Decode) (k : Key) : Option signature.Answer → Cell → Prop
  | answer {a f} (read : decode k a f) (test : flag a = !f.patterns.isEmpty) :
      Reflects decode k (some a) (.fact f)
  | cycle : Reflects decode k none .meaningless

def Resolved (h : Table) (decode : Decode) (a : Assignment) (s : Reading)
    (ks : List Key) : Prop :=
  ∀ k ∈ ks, s.waiting.val[k.val]? ≠ some true → ∀ v, Extends a.values.val v →
    Reflects decode k (Rounds.cell s k) (h.bits v k.val)

def Present (s : Reading) (ks : List Key) : Prop :=
  ∀ k ∈ ks, s.waiting.val[k.val]? ≠ some true

def observedFacts (d : Domain) (decode : Decode) : Votes.Decoding :=
  fun facts f => List.Forall₂
    (fun k (a : Option signature.Answer) => ∃ t, a = some t ∧ decode k t (f k.val))
    d.keys.val facts.val

def stateView (h : Table) (d : Domain) (decode : Decode) (ready : Ready) : Outlook :=
  ⟨ready,fun a s => Rounds.valid s d.keys.val ∧ Present s d.keys.val ∧
    Resolved h decode a s d.keys.val,h.bits⟩

structure KeyOrder (h : Table) (d : Domain) : Prop where
  keys : ids d.keys.val = h.model.keys
  links : h.keys = d.links.val
  matchLinks : ids h.keys = KatLang.SignatureCompletion.links h.model
  distinct : d.links.val.Nodup
  inside : ∀ k ∈ d.links.val, k ∈ d.keys.val

end RustM4.Support
