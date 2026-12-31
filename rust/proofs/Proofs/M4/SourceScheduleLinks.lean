import Proofs.M4.SourceScheduleKnown
import Proofs.M4.SourceScheduleReceiver

/-! A selected member leads to the summary of its body. A possible
run-time receiver can wait or resolve to a run-time link, but cannot
supply an index into another summary. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel «structure»

def Endpoints (f : Facts) : Prop :=
  ∀ t ∈ f.summaries.val, ∀ b, t.endpoint = .Body b → b.val < f.summaries.val.length

def Follows (f : Facts) (call : Result Link) : Prop :=
  ∃ k, call = .ok k ∧ Linked f k

variable {g : graph.Graph} {f : Facts} {i : graph.Instance} {n : graph.Node}

theorem follows_target (bounds : Endpoints f) (room : i.val < f.summaries.val.length) :
    Follows f (.ok (.Target i)) := by
  refine ⟨_,rfl,?_⟩
  rintro j eq
  cases eq
  have read := List.getElem?_eq_getElem room
  exact ⟨_,read,bounds _ (List.mem_of_getElem? read)⟩

private theorem property_link {m : graph.Member} (bounds : Endpoints f)
    (present : Located g f m) :
    Follows f (Aeneas.Std.bind (graph.Graph.property g m) fun p => .ok (.Target p.body)) := by
  obtain ⟨p,read,size⟩ := present
  rw [(Admit.property_iff g m p).mpr read,bind_ok]
  exact follows_target bounds size

theorem follows_runtime {t : Summary} {e : graph.Expression}
    (stored : f.summaries.val[i.val]? = some t) (row : t.row = some n)
    (read : graph.Graph.expr g n = .ok e) (safe : RuntimeLink g f i n) :
    Follows f (queries.Facts.runtime_link f g i n) := by
  obtain ⟨o,call⟩ := member_reference_read stored row read safe
  rw [queries.Facts.runtime_link,call,bind_ok]
  cases o with
  | none => exact ⟨_,rfl,by simp [Linked]⟩
  | some b =>
    cases b
    · exact ⟨_,rfl,by simp [Linked]⟩
    simp only [ite_true,Lookup.summary stored,bind_ok]
    cases t.extent <;> exact ⟨_,rfl,by simp [Linked]⟩

theorem follows_name {r : Reference} (bounds : Endpoints f) (names : Names g f r) :
    Follows f (match r.resolution with
      | .Unused => .ok .Calculation
      | .Pending => .ok .Pending
      | .Present => .ok .Pending
      | .Missing => .ok .Calculation
      | .Parameter _ => .ok (.Runtime n)
      | .Direct m => Aeneas.Std.bind (graph.Graph.property g m) fun p => .ok (.Target p.body)
      | .Opened _ m => Aeneas.Std.bind (graph.Graph.property g m) fun p => .ok (.Target p.body)
      | .Ambiguous _ => .ok .Calculation) := by
  cases h : r.resolution <;> try exact ⟨_,rfl,by simp [Linked]⟩
  all_goals exact property_link bounds (names _ (by simp [h,Roles.selected]))

theorem follows_dot {r : Reference} (bounds : Endpoints f)
    (names : ∀ k, r.route = .Declared k → Located g f k)
    (runtime : Follows f (queries.Facts.runtime_link f g i n)) :
    Follows f (match r.route with
      | .Pending => .ok .Pending
      | .Declared k => Aeneas.Std.bind (graph.Graph.property g k) fun p => .ok (.Target p.body)
      | .BranchOnly _ => .ok .Calculation
      | .Failure => .ok .Calculation
      | .Intrinsic m v =>
        match v with
        | .String | .Invoke | .Arguments =>
          match m with
          | .May => queries.Facts.runtime_link f g i n
          | .Always => .ok .Calculation
        | .Algorithm => .ok (.Runtime n)
      | .Extension m =>
        match m with
        | .May => queries.Facts.runtime_link f g i n
        | .Always => .ok .Calculation) := by
  cases h : r.route <;> try exact ⟨_,rfl,by simp [Linked]⟩
  case Declared k => exact property_link bounds (names k h)
  case Intrinsic m v =>
    cases v <;> cases m <;> first | exact runtime | exact ⟨_,rfl,by simp [Linked]⟩
  case Extension m => cases m <;> first | exact runtime | exact ⟨_,rfl,by simp [Linked]⟩

end RustM4.Configured.Schedule
