import Proofs.M4.SourceClauseArrivalDetected
import Proofs.M4.SourceFinalSurveyReplay

/-! The shape check keeps both the length and the outer width at each answer index. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open scoped Access.Root
open SourceFinalSurvey
variable {c d : signature.Selection} {m u' : budget.Meter} {t : overlay.Map}

/-- Only the part below the outermost pattern vector needs separate payment. -/
def Paid (g : graph.Graph) (n : Nat) (a : signature.Answer) :=
  ∃ ps, Roles.Group g a.patterns ps ∧ ps.length ≤ Ownership.HeadLists.width g a.patterns.val + n

def Covered (g : graph.Graph) (w : Nat → Nat) (xs : alloc.vec.Vec (Option signature.Answer)) :=
  ∀ i a, xs.val[i]? = some (some a) → Paid g (w i) a

private theorem matching_width {a b : signature.Answer}
    (same : signature.shapes.same g a b = .ok true) :
    Ownership.HeadLists.width g a.patterns.val = Ownership.HeadLists.width g b.patterns.val := by
  unfold signature.shapes.same at same
  obtain ⟨_,_,same⟩ := returned same
  split at same
  swap
  · cases Result.ok_injective same
  obtain ⟨z,start,empty⟩ := Stack.fresh (graph.Patterns × graph.Patterns × Usize)
  obtain ⟨s,push,one⟩ := empty.push (a.patterns,b.patterns,0#usize) (by
    simp only [List.length_nil]; have := RustM3.spaceForSource; omega)
  obtain ⟨_,pop,_⟩ := one.pop
  rw [start,bind_ok,push,bind_ok,signature.shapes.same_loop.eq_def,pop,bind_ok] at same
  simp only [uncurry_apply_pair] at same
  split at same
  swap
  · rename_i eq
    have e : a.patterns = b.patterns := by apply eqval.mpr; simpa using eq
    rw [e]
  obtain ⟨_,first,same⟩ := returned same
  obtain ⟨_,second,same⟩ := returned same
  obtain ⟨v,get,one⟩ := items first
  obtain ⟨w,hit,two⟩ := items second
  split at same
  · cases Result.ok_injective same
  rename_i eq
  have len : v.val.length = w.val.length := by
    rw [← one,← two]
    simpa using eq
  simp [Ownership.HeadLists.width,row,get,hit,len]

theorem Paid.same {a b : signature.Answer} {n} (ok : Paid g n a)
    (same : signature.shapes.same g a b = .ok true) : Paid g n b := by
  obtain ⟨_,old,low⟩ := ok
  obtain ⟨ys,path,eq⟩ := same_group old same
  exact ⟨ys,path,by rwa [eq,← matching_width same]⟩

private def Published (g : graph.Graph) (w : Nat → Nat) (c d : signature.Selection) : Prop :=
  d = {c with answers := d.answers} ∧
  (Covered g w c.answers → Covered g w d.answers)

private theorem published_loop (g w) : ∀ it c, Returns (Published g w c)
    (signature.replay.Replay.publish_loop it g c) := by
  apply signature.replay.Replay.publish_loop.fixpoint_induct g
    (motive := fun loop => ∀ it c, Returns (Published g w c) (loop it c))
  · frame_admissible
  · intro loop ih it c out run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,id⟩
    | some item =>
      obtain ⟨⟨v,back⟩,one,run⟩ := returned run
      obtain ⟨⟨o,fill⟩,two,run⟩ := returned run
      have slot : c.answers.val[item.1.val]? = o ∧
          ∀ x, (back (fill x)).val = c.answers.val.set_opt item.1.val x := by
        cases Result.ok_injective one
        cases Result.ok_injective ((RustM3.update c.answers item.1).symm.trans two)
        exact ⟨rfl,fun x => Slice.set_opt_val_eq _ _ x⟩
      have next : ∀ x, loop it1 {c with answers := back (fill x)} = .ok out →
          (∀ a, x = some (some a) → Covered g w c.answers → Paid g (w item.1.val) a) →
          Published g w c out := by
        intro x call valid
        obtain ⟨eq,walks⟩ := ih _ _ _ call
        refine ⟨eq,fun old => walks ?_⟩
        intro i a hit
        change (back (fill x)).val[i]? = some (some a) at hit
        rw [slot.2] at hit
        cases x with
        | none => rw [SourceLocating.unset] at hit; exact old i a hit
        | some z =>
          have changeAt := RustM3.write_val c.answers item.1 z
          change (c.answers.slice.set_opt item.1 (some z)).val = _ at changeAt
          rw [Slice.set_opt_val_eq] at changeAt
          rw [← show c.answers.slice.val = c.answers.val from rfl,changeAt] at hit
          by_cases eq : item.1.val = i
          · subst i
            have low := (List.getElem?_eq_some_iff.mp hit).choose
            rw [List.length_set] at low
            rw [List.getElem?_set_self low] at hit
            cases hit
            exact valid a rfl old
          rw [List.getElem?_set_ne eq] at hit
          exact old i a hit
      have keep : ∀ a, o = some (some a) → Covered g w c.answers → Paid g (w item.1.val) a :=
        fun a here old => old _ a (slot.1.trans here)
      rcases o with _|(_|answer)
      · exact next _ run keep
      · exact next _ run keep
      · obtain ⟨b,compare,run⟩ := returned run
        obtain ⟨_,check,run⟩ := returned run
        cases b with
        | false => simp [massert] at check
        | true =>
          simp only [massert,ite_true,bind_ok] at run
          split at run
          · apply next _ run
            intro a eq old
            cases eq
            exact (keep _ rfl old).same compare
          exact next _ run keep

private theorem published {r} (call : signature.replay.Replay.publish r g c = .ok d) :
    Published g w c d := by
  unfold signature.replay.Replay.publish at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact published_loop _ _ _ _ _ call

private structure Remains (h : graph.Graph) (w : Nat → Nat) (c d : signature.Selection) : Prop where
  system : d.system = c.system
  walks : Covered h w c.answers → Covered h w d.answers

private theorem replay_fields {lifted}
    (call : signature.replay.resolve g s t c m = .ok (lifted,h,d,u')) :
    Remains h w c d := by
  unfold signature.replay.resolve at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨y,_,_,_⟩,first,call⟩ := returned call
  have same : y = c.system  := (prior% SourceFinalSurveyReplay Configured.SourceFinalSurvey.classified) _ _ _ _ _ _ _ first
  subst y
  simp only [uncurry_apply_pair] at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨rfl,id⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,write,call⟩ := returned call
    obtain ⟨frame,walks⟩ := published (w := w) write
    cases Result.ok_injective call
    exact ⟨by rw [frame],walks⟩
  cases Result.ok_injective call
  exact ⟨rfl,id⟩

theorem Covered.after {xs} (bill : Covered g w xs) (more : Adds g h) :
    Covered h w xs := by
  intro i a hit
  obtain ⟨ps,walk,cap⟩ := bill _ _ hit
  obtain ⟨v,read,tree⟩ := walk.located
  have there := more.kept read
  refine ⟨ps,⟨⟨v,there,along (fun _ _ => more.kept) tree⟩,walk.bound⟩,?_⟩
  simpa [Ownership.HeadLists.width,row,read,there] using cap

theorem prepared {b : Analysis} (x : Run b) (bill : Covered x.ready w x.choice.answers) :
    Covered x.picked w b.selection.answers ∧
    b.selection.system.equations.val.map (·.own) = x.choice.system.equations.val.map (·.own) := by
  obtain ⟨_,_,_,_,_,resolve,call,finish⟩ :=
    (prior% SourceFinalSurveyReplay Configured.SourceFinalSurvey.phases) x
  have after := replay_fields (w := w) resolve
  have paid := after.walks (bill.after (resolved_adds resolve))
  unfold SourceSealing.sealing at call
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  obtain ⟨⟨_,_⟩,two,call⟩ := returned call
  have kept := (prior% SourceFinalSurveyClosing Configured.SourceFinalSurvey.Fixed.trans)
    ((prior% SourceFinalSurveyClosing Configured.SourceFinalSurvey.close_fixed) _ _ _ _ _ _ _ one)
    ((prior% SourceFinalSurveyClosing Configured.SourceFinalSurvey.seal_fixed) _ _ _ _ _ two)
  have last := SourceSealing.marked_flags call
  rw [finish,last.1]
  dsimp only
  erw [kept.2,kept.1.1,after.system]
  exact ⟨paid,rfl⟩

theorem from_plan {eqs ans plans} (path : Lifting.Plans c g s eqs ans plans)
    (id : graph.Patterns) (hit : ∃ plan ∈ plans, plan.parameters = id) :
    id ∈ eqs.map (·.own) ∨ ∃ a : signature.Answer, some a ∈ ans ∧ a.patterns = id := by
  induction path with
  | empty => simp at hit
  | step used _ _ ih =>
    obtain ⟨plan,mem,rfl⟩ := hit
    rcases List.mem_cons.mp mem with rfl | old
    · cases used with
      | absent => exact .inl (by simp)
      | @answer a l read =>
        dsimp only
        split
        · exact .inl (by simp)
        exact .inr ⟨a,List.mem_cons_self,rfl⟩
    rcases ih ⟨_,old,rfl⟩ with earlier | ⟨a,prior,eq⟩
    · exact .inl (by simp only [List.map_cons]; exact .tail _ earlier)
    exact .inr ⟨a,.tail _ prior,eq⟩

end RustM4.Configured.SourceClauseArrival.Nesting
