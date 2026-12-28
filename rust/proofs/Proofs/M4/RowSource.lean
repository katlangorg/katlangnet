import Relations.M4.RowSource
import Relations.M4.Patterns
import Proofs.M4.TreePlaces

/-! The row correspondence checks the whole root and each occurrence,
including rows after the first missing input. The spelling requirement
is discharged from the actual parameter patterns. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {root : graph.Instance} {a : graph.Algorithm}
  {spell other : graph.Name → KatLang.Ident} {e : exposure.Exposure}
  {wired alt : KatLang.Algorithm} {d : Access.Network} {r : exposure.rows.RowInputs}

theorem Decodes.unique (x : Decodes e g root spell wired) (y : Decodes e g root other alt) :
    wired = alt := HostTree.Data.body.inj (HostTree.view_one x y)

theorem Decodes.changed (x : Decodes e g root spell wired) (j : Nat)
    (diff : wired.output[j]? ≠ alt.output[j]?) : ¬ Decodes e g root other alt := by
  intro y
  exact diff (congrArg (fun w : KatLang.Algorithm => w.output[j]?) (x.unique y))

theorem Decodes.fields (x : Decodes e g root spell wired)
    (stored : g.bodies.val[root.val]? = some a) (inferred : a.kind = .Inferred) :
    (∃ v ps, g.patterns.val[a.parameters.val]? = some v ∧ HostTree.Parameters g spell v.val ps) ∧
    ∃ v, g.rows.val[a.output.val]? = some v ∧
      List.Forall₂ (fun n expr => HostTree.View g (reads e) spell (.node n) (.expr expr))
        v.val wired.output := by
  cases x with
  | ordinary whole _ params names _ _ output _ =>
    cases Option.some.inj (whole.stored.symm.trans stored)
    cases output with
    | bundle get rows => exact ⟨⟨_,_,params,names⟩,_,get,HostTree.rows_each rows⟩
  | family whole kind | «alias» whole kind | native whole kind =>
    cases Option.some.inj (whole.stored.symm.trans stored)
    rw [inferred] at kind
    cases kind

private theorem corresponding {α β : Type} {P : α → β → Prop} {ns es}
    (pairs : List.Forall₂ P ns es) (i : Nat) (lt : i < ns.length) :
    ∃ n expr, ns[i]? = some n ∧ es[i]? = some expr ∧ P n expr := by
  induction pairs generalizing i with
  | nil => simp at lt
  | cons h _ ih =>
    cases i with
    | zero => exact ⟨_,_,rfl,rfl,h⟩
    | succ i => exact ih i (by simpa using lt)

theorem paired (table : RowTable g root a d) (x : Decodes e g root spell wired)
    (stored : g.bodies.val[root.val]? = some a) (inferred : a.kind = .Inferred) :
    Paired g root a d e spell wired := by
  obtain ⟨v,get,count,rows⟩ := table.assigned
  obtain ⟨_,_,get',items⟩ := x.fields stored inferred
  cases Option.some.inj (get'.symm.trans get)
  refine ⟨v,get,items.length_eq,count,?_⟩
  intro i lt
  obtain ⟨slot,port⟩ := rows i lt
  obtain ⟨node,expr,atNode,atExpr,view⟩ := corresponding items i lt
  exact ⟨node,slot,expr,atNode,port,atExpr,view⟩

theorem RowTable.distinct (table : RowTable g root a d) {i j slot}
    (h : RowAt d root i slot) (q : RowAt d root j slot) : i = j :=
  (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp h.1).choose table.unique).mp
    (h.1.trans q.1.symm)

theorem knownPatterns {ps qs flat} (decoded : HostTree.Parameters g spell ps qs)
    (expanded : Patterns.Expansion g ps flat) :
    ∀ n ∈ flat.filterMap Patterns.capture, HostTree.Worded g spell n := by
  induction decoded generalizing flat with
  | nil => cases expanded; simp
  | capture kind _ known _ ih =>
    cases expanded with
    | node contents inner tail =>
      simp [Patterns.Contents,Patterns.child,kind] at contents
      subst_vars
      cases inner
      simp only [List.filterMap_cons,Patterns.capture,kind,List.nil_append,List.mem_cons]
      rintro n (rfl|later)
      · exact known
      exact ih tail _ later
  | sequence kind get _ _ one two | list kind get _ _ one two | unpacking kind get _ _ one two =>
    cases expanded with
    | node contents inner tail =>
      simp only [Patterns.Contents,Patterns.child,kind] at contents
      obtain ⟨_,seen,rfl⟩ := contents
      cases Option.some.inj (seen.symm.trans get)
      intro n mem
      simp only [List.filterMap_cons,Patterns.capture,kind,List.filterMap_append,List.mem_append] at mem
      exact mem.elim (fun h => one inner n h) (fun h => two tail n h)

theorem decoded_names {v : alloc.vec.Vec graph.Pattern} {flat needs count}
    (x : Decodes e g root spell wired) (stored : g.bodies.val[root.val]? = some a)
    (inferred : a.kind = .Inferred) (params : g.patterns.val[a.parameters.val]? = some v)
    (tree : Patterns.Expansion g v.val flat)
    (req : Required (Patterns.binders flat) needs count (r.names.val.map (·.val))) :
    Names g spell r := by
  obtain ⟨⟨_,_,atV,patterns⟩,_⟩ := x.fields stored inferred
  cases Option.some.inj (atV.symm.trans params)
  intro group mem n hit
  obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp atJ).choose
  have countOk := req.2.1
  rw [List.length_map] at countOk
  have found := req.2.2 j (by omega)
  rw [List.getElem?_map,atJ,Option.map_some] at found
  rw [Option.some.inj found] at hit
  exact knownPatterns patterns tree n (List.mem_eraseDups.mp (List.mem_filter.mp hit).1)

end RustM4.Rows
