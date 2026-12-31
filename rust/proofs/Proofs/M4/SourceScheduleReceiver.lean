import Proofs.M4.SourceScheduleHead
import Proofs.M4.RowRole

/-! Address checks for the run-time link of a possibly missing dot.
The receiver is inspected only for a block or a named property at
the head of the path. A parameter does not need that lookup. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Structural «structure»

def Receiver (g : graph.Graph) (f : Facts) (n : graph.Node) : Prop :=
  ∃ q d m, Layout g q d ∧ preflight.Part.Expr n ∈ d.nodes ∧ Below d (.Expr n) m ∧
    ∀ j e, queries.path_head g n = .ok j → graph.Graph.expr g j = .ok e →
      match e.term with
      | .Read _ => ∃ r, f.references.val[j.val]? = some r ∧
          (Roles.selected r.resolution ≠ none → n.val < f.references.val.length)
      | .Block _ => n.val < f.references.val.length
      | _ => True

def RuntimeLink (g : graph.Graph) (f : Facts) (i : graph.Instance) (n : graph.Node) : Prop :=
  ∃ a xs, g.bodies.val[i.val]? = some a ∧ Ownership.containsRows g a.output xs ∧
    (xs.length = 1 → ∀ e, graph.Graph.expr g n = .ok e →
      ∀ j b c u v, e.term = .Dot j b c u v → Receiver g f j)

variable {g : graph.Graph} {f : Facts} {i : graph.Instance} {n : graph.Node}

private theorem receiver_read (low : n.val < f.references.val.length) :
    ∃ o, (Aeneas.Std.bind (Facts.reference f n) fun r =>
      if r.non_runtime then Result.ok (some false) else
        match r.receiver with
        | .Pending => .ok none
        | .Known _ => .ok (some false)
        | .Runtime _ => .ok (some true)
        | .Value => .ok (some false)
        | .Failure => .ok (some false)) = .ok o := by
  have look := Roles.reference (n := n) (f := f) (List.getElem?_eq_getElem low)
  generalize f.references.val[n.val]'low = r at look
  rw [look,bind_ok]
  split
  · exact ⟨_,rfl⟩
  cases r.receiver <;> exact ⟨_,rfl⟩

theorem member_reference_read {t : Summary} {e : graph.Expression}
    (stored : f.summaries.val[i.val]? = some t) (row : t.row = some n)
    (read : graph.Graph.expr g n = .ok e) (safe : RuntimeLink g f i n) :
    ∃ o, queries.Facts.member_reference f g i = .ok o := by
  obtain ⟨a,xs,body,rows,receiver⟩ := safe
  obtain ⟨o,call,arity⟩ := Roles.single_row rows
  rw [queries.Facts.member_reference,(Admit.body_iff g i a).mpr body,bind_ok,call,bind_ok]
  cases o
  case none => exact ⟨_,rfl⟩
  have single : xs.length = 1 := by simpa using arity.symm
  simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
    Lookup.summary stored,bind_ok,row,read]
  cases eq : e.term <;> try exact ⟨_,rfl⟩
  obtain ⟨_,_,_,lay,here,dep,demand⟩ := receiver single e read _ _ _ _ _ eq
  obtain ⟨j,h,path,get,_⟩ := path_head lay here dep
  have head := demand j h path get
  simp only [path,bind_ok,get]
  cases term : h.term <;> try exact ⟨_,rfl⟩
  case Block =>
    rw [term] at head
    exact receiver_read head
  case Read =>
    rw [term] at head
    obtain ⟨r,index,low⟩ := head
    simp only [Roles.reference index,bind_ok]
    cases res : r.resolution <;> try exact ⟨_,rfl⟩
    all_goals exact receiver_read (low (by simp [res,Roles.selected]))

end RustM4.Configured.Schedule
