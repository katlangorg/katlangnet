import Proofs.M4.SourceCopyAccess

/-! A pending stack has two sources of work. Its own visits and
exits are paid individually. Unscheduled bodies are paid from the
reserve, regardless of how often the graph points at them. -/

namespace RustM4.Clauses.CopyWalk

open Aeneas.Std katlang_kernel materialization.copy

/-- Only steps which can allocate new body handles need a separate
destination argument. Leave and close preserve the bound directly. -/
structure Allocations : Prop where
  roots : ∀ {g h : graph.Graph} {c d : Copies} {roots : Slice graph.Instance},
    Copies.new = .ok c → Copies.of_loop0 ⟨roots,0⟩ g c = .ok (h,d) →
    Destinations g.bodies.val.length h d
  enter : ∀ {first : Nat} {g h : graph.Graph} {c d : Copies}
    {text : Slice materialization.Original} {i : graph.Instance},
    CopyState g c → Destinations first g c → Copies.enter c g text i = .ok (d,h) →
    Destinations first h d
  visit : ∀ {first : Nat} {g h : graph.Graph} {c d : Copies} {n : graph.Node},
    CopyState g c → Destinations first g c → Copies.visit c g n = .ok (d,h) →
    Destinations first h d

variable {a g h : graph.Graph} {text : Slice materialization.Original}
  {b : Budget a text} {c d : Copies} {xs : List Step} {due : Nat}

def Known (b : Budget a text) (c : Copies) : Step → Prop
  | .Body i | .Close i => i ∈ b.domain ∧ ∃ j, Ownership.Entry c.bodies i 0#usize j
  | .Visit n | .Leave n => n ∈ b.expressions

structure State (b : Budget a text) (g : graph.Graph) (c : Copies)
    (xs : List Step) (unpaid : List graph.Instance) : Prop where
  ok : CopyState g c
  kept : Retained a g
  dest : Destinations a.bodies.val.length g c
  paid : Covered c b.domain unpaid
  known : ∀ x ∈ xs, Known b c x

def remaining (b : Budget a text) (xs : List Step) (unpaid : List graph.Instance) :=
  reserve b.cost unpaid + work b.cost xs

theorem State.pop {x : Step} {unpaid} (prior : State b g c (x :: xs) unpaid) (w) :
    State b g {c with work := w} xs unpaid :=
  ⟨⟨⟨prior.ok.nodes,prior.ok.bodies,prior.ok.unique,prior.ok.pairs⟩,
    prior.ok.small,prior.ok.targets⟩,prior.kept,prior.dest.stack w,prior.paid,
    fun y m => prior.known y (List.mem_cons_of_mem _ m)⟩

theorem State.queue {unpaid js} (prior : State b g c xs unpaid)
    (step : Enqueued g c h d xs js) (valid : js ⊆ b.domain) (once : js.Nodup)
    (dest : Destinations a.bodies.val.length h d)
    (room : Room g (remaining b xs unpaid)) :
    ∃ ys left, Stack d.work ys ∧ State b h d ys left ∧
      Room h (remaining b ys left) ∧ remaining b ys left ≤ remaining b xs unpaid := by
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost prior.paid step valid once
  refine ⟨_,left,step.pending,⟨step.ok,prior.kept.enqueued step,dest,paid,?_⟩,
    room.queue step eq.le,le_trans (Nat.le_add_right _ _) eq.le⟩
  intro y m
  rcases List.mem_append.mp m with fresh | old
  · obtain ⟨i,rev,rfl⟩ := List.mem_map.mp fresh
    have mem := List.mem_reverse.mp rev
    exact ⟨valid mem,(step.fresh i mem).2⟩
  have known := prior.known y old
  cases y with
  | Body i | Close i =>
    obtain ⟨hit,j,get⟩ := known
    exact ⟨hit,j,step.old _ _ get⟩
  | Visit | Leave => exact known

end RustM4.Clauses.CopyWalk
