import Proofs.M4.ReaderRecovery
import Proofs.M4.Builder

/-! Address conditions on a partial syntax arena. The document fixes
the number table. Its final tree can be different from the one under
construction, and there is no reachability filter on allocated cells. -/

namespace RustM4.ParserRoom

open Aeneas.Std katlang_kernel RustM3 RustM2

structure Entries (t : Units) (d : raw.Document) (a : raw.Tree) : Prop where
  nodes : ∀ e ∈ a.nodes.val, Argument t d e.form
  patterns : ∀ v ∈ a.patterns.val, ∀ x ∈ v.val, Head t d x
  scopes : ∀ s ∈ a.bodies.val, s.opens.val < Usize.max ∧ s.output.val < Usize.max

variable {t : Units} {d : raw.Document} {a b : raw.Tree}

theorem Entries.tables (ok : Entries t d d.tree)
    (room : 1 + Lowering.allocationCount d ≤ Usize.max) : Tables t d :=
  ⟨room,ok.nodes,ok.patterns,ok.scopes⟩

theorem Entries.start (w : Driver.SourceFile) (d : raw.Document) :
    Entries w.text d w.initial.tree := by
  rw [w.start.allocated]
  constructor <;> simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
    Machine.extend,Machine.noneDeclared,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  have := Driver.platform
  omega

theorem push_slot {α : Type} {v u : Vec α} {x : α}
    (call : alloc.vec.Vec.push v x = .ok u) :
    (alloc.vec.Vec.len v).val < Usize.max := by
  have max := u.property
  rw [Host.pushedAny call,List.length_append,List.length_singleton] at max
  simpa using max

theorem slot_update {α : Type} {P : α → Prop} {v : Vec α} {x : α} {i : Usize}
    (old : ∀ y ∈ v.val, P y) (safe : P x) : ∀ y ∈ (write v i x).val, P y := by
  rw [write_val]
  generalize v.val = ys at old ⊢
  generalize i.val = j
  induction ys generalizing j with
  | nil => simp
  | cons y ys ih =>
    cases j
    · exact List.forall_mem_cons.mpr ⟨safe,(List.forall_mem_cons.mp old).2⟩
    · exact List.forall_mem_cons.mpr ⟨old y (List.mem_cons_self ..),
        ih (List.forall_mem_cons.mp old).2 _⟩

theorem Entries.push_expr {e i} (ok : Entries t d a)
    (call : raw.Tree.push_expr a e = .ok (i,b)) (safe : Argument t d e.form) :
    Entries t d b := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨?_,ok.patterns,ok.scopes⟩
  intro f mem
  change f ∈ v.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with prior | last
  · exact ok.nodes _ prior
  cases List.mem_singleton.mp last
  exact safe

theorem Entries.emit {f pos n i} (ok : Entries t d a)
    (call : raw.Tree.emit a f pos n = .ok (i,b)) (safe : Argument t d f) :
    Entries t d b := by
  rw [raw.Tree.emit] at call
  exact ok.push_expr call safe

theorem Entries.bundle {i} (ok : Entries t d a) (call : raw.Tree.bundle a = .ok (i,b)) :
    Entries t d b ∧ i.val < Usize.max := by
  rw [raw.Tree.bundle] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨ok.nodes,ok.patterns,ok.scopes⟩,push_slot push⟩

theorem Entries.body {out written id} (ok : Entries t d a)
    (call : raw.Tree.body a out written = .ok (id,b)) (small : out.val < Usize.max) :
    Entries t d b := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨o,mid⟩,alloc,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨prior,left⟩ := ok.bundle alloc
  refine ⟨prior.nodes,prior.patterns,?_⟩
  intro s mem
  change s ∈ v.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with old | last
  · exact prior.scopes _ old
  cases List.mem_singleton.mp last
  exact ⟨left,small⟩

end RustM4.ParserRoom
