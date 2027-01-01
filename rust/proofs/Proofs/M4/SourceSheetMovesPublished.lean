import Proofs.M4.SourceSheetMovesUnused

/-! Composition along the visible edges, with an unrestricted
rewrite. The names, storage and role statements are unmodified. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)

variable {o : Opening}

theorem source_sheet_detection_on_source (q : Detected o) (clear : q.a.failure = none)
    (answers : Answers q.toSettled) :
    Extra o.l.program q.h ∧ ∃ u, Publication q.toSettled q.h u ∧
      ∀ i k, Reads o.l.program i k → Visit q i (u.node i) := by
  have pass := detected q clear answers
  exact ⟨pass.growth.extra (by decide) (by decide),move q,pass.published,
    pass.visits (Offsite.unused _ clear)⟩

variable {u v : Move} {s : Settled o} {h k : graph.Graph}

private theorem compose {x y z : graph.Expression}
    (one : Moved u.node u.row x y) (two : Moved v.node v.row y z) :
    Moved (u.thenMove v).node (u.thenMove v).row x z := by
  refine ⟨two.site.trans one.site,two.extent.trans one.extent,?_⟩
  have a := one.shape
  have b := two.shape
  generalize x.term = t at a ⊢
  cases t <;> simp only at a ⊢ <;> rw [a] at b <;> exact b

theorem Publication.trans (one : Publication s h u) (two : Carries h k v) :
    Publication s k (u.thenMove v) := by
  constructor
  · intro i x get
    obtain ⟨y,hit,kind,edges,formal,empty⟩ := one.bodies i x get
    obtain ⟨z,at_,defn,targets,rows,head,full⟩ := two.bodies i y hit
    exact ⟨z,at_,defn.trans kind,fun live => by
      obtain ⟨opens,out⟩ := edges live
      exact ⟨by rw [targets,opens]; rfl,by rw [rows,out]; rfl⟩,
      fun eq => (head (by rwa [kind])).trans (formal eq),fun e old => full e (empty e old)⟩
  · intro i ns bundle live
    simpa only [Move.thenMove,List.map_map,Function.comp_apply] using two.rows _ _ (one.rows _ _ bundle live)
  intro i x get live
  obtain ⟨y,hit,first⟩ := one.nodes i x get live
  obtain ⟨z,at_,last⟩ := two.nodes _ _ hit
  exact ⟨z,at_,compose first last⟩

private theorem earlier {α : Type} {xs ys : List α} (old : xs <+: ys) :
    Lowering.Keeps xs ys := by
  obtain ⟨tail,rfl⟩ := old
  intro i x get
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]

theorem Publication.chosen (one : Publication s h u) (lists : Lists h k)
    (old : h.patterns.val <+: k.patterns.val) : Publication s k u := by
  have same := congrArg graph.Graph.bodies lists.eq
  refine ⟨?_,by rw [lists.eq]; exact one.rows,by rw [lists.eq]; exact one.nodes⟩
  intro i x get
  obtain ⟨y,hit,kind,edges,formal,empty⟩ := one.bodies i x get
  refine ⟨y,by rw [same]; exact hit,kind,edges,formal,?_⟩
  intro eq vac
  obtain ⟨ps,read,nil⟩ := empty eq vac
  exact ⟨ps,earlier old _ _ read,nil⟩

structure Presented (s : Settled o) (r : Analysis) (u : Move) : Prop where
  stable : Access.Placement.Stable o.l.program r.program
  moved : Publication s r.program u
  direct : ∀ i k m, Reads o.l.program i k → Points r.facts i (.Direct m) →
    Written r.map (u.node i) i ∧ Reads r.program (u.node i) k
  formal : ∀ i k b, Reads o.l.program i k → Points r.facts i (.Parameter b) →
    Written r.map (u.node i) i ∧
      ∃ y, r.program.nodes.val[(u.node i).val]? = some y ∧ y.term = .Parameter k

variable {q : Edited o} {r : Analysis}

theorem printed (seen : Reported q r)
    (one : Publication q.toSettled q.h u) (roles : Roles q.toDetected u)
    (old : q.h.patterns.val <+: q.k.patterns.val)
    (two : Carries q.k q.z v) (names : Names q v) : Presented q.toSettled r (u.thenMove v) := by
  have same : q.k.nodes = q.h.nodes := by rw [q.toPicked.lists.eq]
  constructor
  · rw [seen.program]
    exact (q.toDetected.kept.stable.trans q.toPicked.lists.spine.stable).trans q.kept.stable
  · rw [seen.program]; exact (one.chosen q.toPicked.lists old).trans two
  · intro i k m get ref
    rw [seen.facts] at ref
    obtain ⟨written,x,hit,term⟩ := roles.direct i k m get ref
    obtain ⟨first,y,read,eq⟩ := names _ _ x k written (by rw [same]; exact hit) (.inl term)
    rw [seen.map,seen.program]
    exact ⟨first,y,read,eq.trans term⟩
  intro i k b get ref
  rw [seen.facts] at ref
  obtain ⟨written,x,hit,term⟩ := roles.formal i k b get ref
  obtain ⟨first,y,read,eq⟩ := names _ _ x k written (by rw [same]; exact hit) (.inr term)
  rw [seen.map,seen.program]
  exact ⟨first,y,read,eq.trans term⟩

end RustM4.Sheet.SourceSheetMoves
