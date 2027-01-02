import Proofs.M4.SourceClauseArrivalAtoms

/-! A list continuation under an ordinary expression has a private
destination. Its immediate owner can be neither a suspended target
nor a consumer of another value. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList
open Meter (token_is past queued)

private theorem active_key {k : Nat} (hit : k ∈ keys xs) :
    ∃ b ∈ buffers xs, b.val = k := by
  obtain ⟨x,mem,here⟩ := List.mem_flatMap.mp hit
  cases x with
  | Body task =>
    cases task <;> try solve | cases here
    all_goals
      exact ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,(List.mem_singleton.mp here).symm⟩
  | Expr | Pattern | Exit => cases here

def PrivateRow (s : parser.Stack) (out : raw.Bundle) :=
  ∀ xs, Machine.Pending s xs → Quiet xs → out.val ∉ keys xs

theorem private_row {lines} (seen : Reached w p) (live : p.input.stopped = false)
    (pop : parser.Stack.pop p.stack = .ok (some (.Expr (.More out lines)),s)) :
    PrivateRow s out := by
  intro xs tail quiet hit
  obtain ⟨_,pending,own⟩ := SourceOwnedList.reached seen
  have full : Machine.Pending p.stack (.Expr (.More out lines) :: xs) := by
    obtain ⟨_ | ⟨x,ys⟩,stack,_⟩ := SourceOwnedList.reached seen
    · cases Result.ok_injective ((Machine.done stack).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop stack
    cases Result.ok_injective (front.symm.trans pop)
    cases Uses.one_stack rest tail
    exact stack
  cases Uses.one_stack pending full
  obtain ⟨_,_,again,_,run⟩ := Blocks.reached seen
  cases Uses.one_stack again full
  have typed : Blocks.Typed xs false := (run live).1.2
  obtain ⟨⟨y,ys,rfl,order⟩,next⟩ := own.next
  have once : (buffers (y :: ys) ++ stored p.tree).Nodup := next.once
  obtain ⟨rows,_,apart⟩ := List.nodup_append'.mp once
  rcases order with active | ⟨st,rfl,owner⟩
  · have front : buffers (y :: ys) = out :: buffers ys := List.filterMap_cons_some active
    rw [front] at rows
    have away : out.val ∉ keys ys := by
      intro used
      obtain ⟨_,mem,eq⟩ := active_key used
      exact (List.nodup_cons.mp rows).1 (UScalar.eq_of_val_eq eq ▸ mem)
    rw [keys,List.flatMap_cons] at hit
    have today := (List.mem_append.mp hit).resolve_right away
    cases y with
    | Body task =>
      cases task <;> try solve | cases today
      case Target => exact quiet _ List.mem_cons_self
      case More => cases typed.1 rfl
    | Expr | Pattern | Exit => cases today
  obtain ⟨_,mem,eq⟩ := active_key hit
  cases UScalar.eq_of_val_eq eq
  exact apart mem (Outputs.stored owner)

theorem Start.again {m : Parser} {out lines} (h : Start w p q)
    (flow : Flow p.tree p.stack m.tree m.stack i)
    (step : Parser.expression m (.List out lines) = .ok q)
    (empty : key x = []) (none : ¬Due p.input x) (price : i + 2 * added x ≤ fee x)
    (hot : clock q.input = clock p.input → Hot p.input) : Issued p x q := by
  have amount : fee (.Expr (.List out lines)) = 34 := rfl
  have work := flow.trans (expression step)
  by_cases lt : clock p.input < clock q.input
  · exact h.advanced lt empty none work (by rw [amount]; omega)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.borrow empty none work (by rw [amount]; omega) ?_ xs prior
  intro ys after
  exact front (p := p) flow step prior after (h.hot equal (hot equal))

private theorem stored_row {lines units}
    (save : raw.Tree.put a out n = .ok b) (away : PrivateRow s out) (stack : Machine.Pending s xs)
    (live : r.stopped = false) (before : Funded r a (.Expr (.More out lines) :: xs) units) :
    Valid b (keys xs) ∧ Quiet xs ∧ total b xs + 2 * (units + 1) ≤ 190 * clock r + 8 := by
  obtain ⟨ok,safe,i,owed,bound⟩ := before
  rw [cons _ _ _ rfl,owed.zero live id] at bound
  obtain ⟨after,cost⟩ := Meter.private_put save (away _ stack safe.rest) ok
  simp only [fee,total] at bound
  exact ⟨after,safe.rest,by unfold total; omega⟩

private theorem next_list {m : Parser} {lines}
    (h : Start w p q) (away : PrivateRow p.stack out)
    (save : raw.Tree.put p.tree out n = .ok m.tree)
    (same : m.stack = p.stack) (step : Parser.expression m (.List out lines) = .ok q)
    (hot : clock q.input = clock p.input → Hot p.input) :
    Issued p (.Expr (.More out lines)) q := by
  rintro xs stack units funds
  obtain ⟨valid,quiet,bill⟩ := stored_row save away stack h.live funds
  rw [←same] at stack
  obtain ⟨ys,after,work⟩ := expression step xs stack
  obtain ⟨final,safe,used⟩ := work valid quiet
  simp only [fee] at used
  by_cases lt : clock p.input < clock q.input
  · exact ⟨ys,after,final,.inl safe,0,.clear,by simp only [added]; omega⟩
  have eq := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  have owed := front (p := m) (Flow.refl m.tree m.stack) step stack after (h.hot eq (hot eq))
  exact ⟨ys,after,final,.inl safe,123,owed,by simp only [added]; omega⟩

private theorem repeated {m : Parser} {lines}
    (h : Start w p q) (away : PrivateRow p.stack out) (save : raw.Tree.put p.tree out n = .ok m.tree)
    (same : m.stack = p.stack) (step : Parser.expression m (.List out lines) = .ok q)
    (lt : clock p.input < clock m.input) :
    Issued p (.Expr (.More out lines)) q := by
  rw [←queued step] at lt
  exact next_list h away save same step (fun eq => by omega)

theorem more {out lines} (h : Start w p q) (away : PrivateRow p.stack out) (run : expression.Parser.more p out lines = .ok q) :
    Issued p (.Expr (.More out lines)) q := by
  rw [expression.Parser.more.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨a,save,run⟩ := returned run
  have finish (tree : q.tree = a) (frames : q.stack = p.stack) :
      Issued p (.Expr (.More out lines)) q := by
    intro xs stack units before
    obtain ⟨valid,quiet,cost⟩ := stored_row save away stack h.live before
    rw [frames,tree]
    have := h.mono
    exact ⟨xs,stack,valid,.inl quiet,0,.clear,by simp only [added]; omega⟩
  obtain ⟨t,read,run⟩ := returned run
  obtain ⟨comma,isComma,run⟩ := returned run
  cases comma
  case true =>
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    · cases Result.ok_injective run; exact finish rfl rfl
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    exact repeated (m := {p with input := r,tree := a}) h away save rfl run
      (Meter.advance h.prior read (by simp [token_is isComma]) take)
  obtain ⟨semi,isSemi,run⟩ := returned run
  cases semi
  case true =>
    obtain ⟨r,issue,run⟩ := returned run
    obtain ⟨⟨_,v⟩,take,run⟩ := returned run
    have lt := past h.prior read (by simp [token_is isSemi]) (Journal.error _ _ _ _ issue) take
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨starts,_,run⟩ := returned run
    cases starts
    case true =>
      obtain ⟨head,_,run⟩ := returned run
      cases head
      case false => exact repeated (m := {p with input := v,tree := a}) h away save rfl run lt
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact finish rfl rfl
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact finish rfl rfl
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨one,_,run⟩ := returned run
    cases one
    case true => cases Result.ok_injective run;exact finish rfl rfl
  all_goals
    obtain ⟨starts,yes,run⟩ := returned run
    cases starts
    · cases Result.ok_injective run;exact finish rfl rfl
    obtain ⟨decl,no,run⟩ := returned run
    cases decl
    case true => cases Result.ok_injective run;exact finish rfl rfl
    obtain ⟨v,_,run⟩ := returned run
    exact next_list (m := {p with input := v,tree := a}) h away save rfl run
      (fun _ => by obtain ⟨u,here,live,last,_⟩ := Meter.starter read yes no; exact ⟨u,here,live,last⟩)

end RustM4.Configured.SourceClauseArrival.Gauge
