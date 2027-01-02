import Proofs.M4.SourceScheduledReadingsResolved
import Proofs.M4.SourceScheduledReadingsStructure
import Proofs.M4.SourceScheduledChecksAims
import Proofs.M4.SourceScheduledReadingsReader

/-! The reader of clauses on the state of an inspected program. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceAdmission.SourceBranches
open SourceScheduledRewriting (distinct_sum)
open SourceScheduledChecks hiding Stored rowed

variable {p g : graph.Graph} {s t : scope.Scopes} {l : Loaded} {a b : Analysis}
  {d : materialization.Deferred} {r : reports.Reports} {e : exposure.Exposure} {m : budget.Meter}
  {i : graph.Instance}

/-- What the reader needs beside: the owner of every answered parameter is stored. -/
structure Readable (a b : Analysis) : Prop extends Walkable b where
  signed : Signed a.program b.facts

private theorem deep_finite {h : Nat} {n : graph.Node} (deep : Deep g h n) : Finite g n := by
  induction deep with
  | @intro h n e xs read list _ ih =>
    refine .intro read fun q k x c dot => ?_
    rw [dot] at list
    cases Option.some.inj list
    exact ih (tagged .Receiver q) (by simp)

private theorem aimed_body (h : Exposed l a b d g s r e m i) {x : graph.Algorithm} {j : Nat}
    (read : g.bodies.val[j]? = some x) :
    ∃ y, b.program.bodies.val[j]? = some y ∧ y.opens = x.opens := by
  have same := congrArg (fun xs : List graph.Algorithm => xs[j]?)
    (Access.Placement.identity_stamp h.stamped).fields
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨y,old,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have one := congrArg graph.Algorithm.opens eq
  exact ⟨y,old,one⟩

/-- The properties of all bodies are the members. -/
theorem broods (h : Exposed l a b d g s r e m i) :
    (g.bodies.val.map fun x : graph.Algorithm => x.properties.val.length).sum =
      g.members.val.length := by
  rw [← h.toStamped.sized.walk,Admit.Walk.total]
  induction g.bodies.val with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append]

/-- On 64 bit the reader has room for every part, edge and path. -/
theorem reader_runs (wide : Usize.max ≠ 4294967295) (h : Exposed l a b d g s r e m i)
    (q : Readable a b) : ∃ y, exposure.clause.read g {scopes := s, facts := b.facts, map := b.map}
      e b.selection m = .ok y ∧ Aligned y.1.pieces := by
  have big := SourceScheduledRewriting.wide_max wide
  have view := h.toJudged.toCovered.mapped
  have sized := h.toStamped.sized
  have count := sized.count
  have thin := narrow_along h.toStamped q.narrow
  have order : s.order = b.scopes.order := by rw [h.covers.frame]
  have once : s.order.val.Nodup := order ▸ resolved_order wide h.toStood h.complete
  have low : ∀ j ∈ s.order.val, j.val < g.bodies.val.length := fun j hit => by
    rw [view.count]
    exact view.ground.listed j hit
  have total := broods h
  have one := distinct_sum g.bodies.val (fun _ => 1) once low (fun _ => 1) (fun _ _ _ _ => le_rfl)
  have two := distinct_sum g.bodies.val (fun x : graph.Algorithm => x.properties.val.length) once low
    (fun j => brood g j.val) (fun j _ x read => by simp [brood,read])
  have three := distinct_sum g.bodies.val (fun _ => 100000000) once low (fun j => aims g j.val)
    (fun j _ x read => by
      unfold aims
      rw [read]
      dsimp only
      split
      · next v row => exact thin.rows v (List.mem_of_getElem? row)
      · exact Nat.zero_le _)
  simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one] at one three
  have parts_ : (s.order.val.map (parts g)).sum =
      (5 * s.order.val.length + 2 * (s.order.val.map fun j => brood g j.val).sum : Nat) := by
    unfold parts
    induction s.order.val with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  have edges_ : (s.order.val.map (edges g)).sum =
      (8 * s.order.val.length + 3 * (s.order.val.map fun j => brood g j.val).sum : Nat) := by
    unfold edges
    induction s.order.val with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; omega
  have work := derived_work h
  have broad : Broad g := by
    refine ⟨100000002,fun j => ?_,by omega⟩
    unfold fan
    split
    · next x read =>
      obtain ⟨xs,list,size,_⟩ := view.children_listed thin (view.terms x (List.mem_of_getElem? read))
      rw [list]
      exact size
    · exact Nat.zero_le _
  refine finishes (read_runs view q.signed (ends_along h.toStamped q.ends) (by omega) broad ?_ m work
    (by rw [parts_]; omega) (by rw [edges_]; omega) (by omega) e b.selection)
  intro j hit x v read row n mem
  obtain ⟨y,old,eq⟩ := aimed_body h read
  obtain ⟨nodes,rows,_⟩ := storages h.toStamped
  have deep := (h.facts.targets j (order ▸ hit) y v old (by rw [rows,eq]; exact row) n mem).1
  exact finite_along nodes (deep_finite deep)

end RustM4.Configured.SourceScheduledReadings
