import Proofs.M4.AbsentBody
import Proofs.M4.InactiveBegin
import Proofs.M4.NoticeHistory

/-! Check the directive at a visited node and retain the actual
untruncated report write. Counter saturation and a full prefix are
covered by the record operation's existing progress theorem. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Reporting

def missing (loc : Option graph.Site) : Event := ⟨.Loading,loc,.Unavailable,.Error⟩

def notified (r : Bag) (found : Bool) (out : Bool × Bag) :=
  ∃ sites : List (Option graph.Site), Writes r out.2 (sites.map missing) ∧
    out.1 = (found || !sites.isEmpty)

theorem noted {r u : Bag} {loc : Option graph.Site} {out} (found : Bool)
    (write : reports.Reports.error r .Loading loc .Unavailable = .ok u)
    (later : notified u true out) : notified r found out := by
  obtain ⟨sites,tail,seen⟩ := later
  exact ⟨loc::sites,.thenDo (.add (missing loc) write) tail,by simpa using seen⟩

theorem decide_load (wordId : graph.Name) (safe : Readable g)
    (inside : n.val < g.nodes.val.length) :
    ∃ choice, modules.directive g wordId n = .ok choice := by
  obtain ⟨e,read⟩ := element inside
  have item : graph.Graph.expr g n = .ok e := by simp [graph.Graph.expr,fetch,read]
  rw [modules.directive,item,bind_ok]
  cases term : e.term
  case Call f r =>
    obtain ⟨v,get⟩ := element (safe.callees e (List.mem_of_getElem? read) f r term)
    have callee : graph.Graph.expr g f = .ok v := by simp [graph.Graph.expr,fetch,get]
    simp only [callee,bind_ok]
    cases v.term
    case Read word =>
      by_cases same : word = wordId <;> simp [same]
    all_goals exact ⟨_,rfl⟩
  all_goals exact ⟨_,rfl⟩

theorem descend (g : graph.Graph) (P : Walk → List Visit → Prop)
    (next : ∀ s xs, (∀ u ys, progress g s xs u ys → P u ys) → P s xs)
    (s : Walk) (xs : List Visit) : P s xs := by
  generalize start : cost s = k
  induction k using Nat.strongRecOn generalizing s xs with
  | ind k ih =>
    generalize level : weight g xs = j
    induction j using Nat.strongRecOn generalizing s xs with
    | ind j inner =>
      apply next
      intro u ys drops
      rcases drops with less|⟨same,less⟩
      · exact ih _ (less.trans_eq start) u ys rfl
      exact inner _ (less.trans_eq level) u ys (same.trans start) rfl

def Finishes (g : graph.Graph) (wordId : graph.Name) (s : Walk) (xs : List Visit) :=
  Ready g s xs → ∀ r found, ∃ out,
    modules.unavailable_loop g r wordId s found = .ok out ∧ notified r found out

theorem loop (wordId : graph.Name) (safe : Readable g) (s xs) : Finishes g wordId s xs := by
  apply descend g (Finishes g wordId)
  intro w tasks ih ready r found
  rw [modules.unavailable_loop]
  cases tasks with
  | nil =>
    rw [Stack.nil ready.stack,bind_ok]
    exact ⟨_,rfl,[],.keep rfl,by simp⟩
  | cons x tail =>
    obtain ⟨a,pop,ok⟩ := ready.take
    obtain ⟨o,u,ys,run,good,done⟩ := step safe ok
    have later := ih u ys done.drops done.ready
    simp only [pop,run,bind_ok,uncurry_apply_pair]
    cases o with
    | none => exact later r found
    | some n =>
      have live := good n rfl
      obtain ⟨choice,test⟩ := decide_load wordId safe live
      simp only [test,bind_ok]
      cases choice with
      | none => exact later r found
      | some args =>
        obtain ⟨e,read⟩ := element live
        have item : graph.Graph.expr g n = .ok e := by simp [graph.Graph.expr,fetch,read]
        obtain ⟨v,write⟩ := report r .Loading e.site .Unavailable .Error
        obtain ⟨out,get,post⟩ := later v true
        refine ⟨out,?_,noted found (loc := e.site) write post⟩
        simp [core.option.Option.is_some,item,reports.Reports.error,write,get]

end RustM4.Configured.Absent
