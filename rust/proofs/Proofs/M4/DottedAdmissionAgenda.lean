import Proofs.M4.DottedAdmissionEnter
import Proofs.M4.PlainCount

/-! Relate the validation stack to the declaration tour. The unprocessed
part of each child list accounts for both the next scan and the entry
it will schedule. Each fresh vertex pays one final scan of its list. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open Structural ParentGraph

-- Resolve the model's overloaded expression notation to ordinary arithmetic here.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul


variable {g : graph.Graph} {d : Network} {root q : Part} {keep : graph.Instance → Bool}
  {R : Regions.Store} {xs ps out : List Part} {w b n : Nat} {jobs : List Job}
  {slots : List admission.aliases.Level}

inductive Reserve (d : Network) : List Part → List Part → List Part → Nat → Nat → Prop where
  | halt {xs : List Part} : Reserve d xs [] xs 0 0
  | skip {q : Part} {xs ps out : List Part} {w b : Nat} : q ∈ xs → Reserve d xs ps out w b →
      Reserve d xs (q::ps) out w b
  | enter {q : Part} {xs ps out : List Part} {w b : Nat} : q ∉ xs →
      Reserve d (xs ++ [q]) (destinations d q ++ ps) out w b →
      Reserve d xs (q::ps) out (w + 1 + 351*(d.children q).length) (b + 32*(d.children q).length)

theorem Reserve.walk (h : Reserve d xs ps out w b) : Tour d xs ps out := by
  induction h with
  | halt => exact .halt
  | skip old _ ih => exact .skip old ih
  | enter fresh _ ih => exact .enter fresh ih

def links (d : Network) (xs : List Part) := (xs.flatMap (destinations d)).length

theorem reserve_for (tour : Tour d xs ps out) :
    ∃ w b, Reserve d xs ps out w b ∧
      w + 351 * links d xs + xs.length = 351 * links d out + out.length ∧
      b + 32 * links d xs = 32 * links d out := by
  induction tour with
  | halt => exact ⟨0,0,.halt,by omega,by omega⟩
  | skip old _ ih =>
    obtain ⟨w,b,ready,eq⟩ := ih
    exact ⟨w,b,.skip old ready,eq⟩
  | @enter q xs _ _ fresh _ ih =>
    obtain ⟨w,b,ready,eq⟩ := ih
    have length : links d (xs ++ [q]) = links d xs + (d.children q).length :=
      by simp [links,destinations]
    rw [length,List.length_append,List.length_singleton] at eq
    exact ⟨_,_,.enter fresh ready,by omega,by omega⟩

def Book (d : Network) (root : Part) (R : Regions.Store) (c : catalog.Catalog) (xs : List Part) :=
  ∀ q, Visited c q 0#usize ↔ q ∈ xs ∧ tracked d root R q

theorem book_step {c c' : catalog.Catalog} {fresh}
    (note : Remembers (tracked d root R q) c q 0#usize fresh c') (book : Book d root R c xs) :
    Book d root R c' (xs ++ [q]) := by
  intro r
  rw [note.saved,book,List.mem_append,List.mem_singleton]
  constructor
  · rintro (⟨old,a⟩|⟨track,rfl,_⟩)
    · exact ⟨.inl old,a⟩
    exact ⟨.inr rfl,track⟩
  rintro ⟨old|rfl,track⟩
  · exact .inl ⟨old,track⟩
  exact .inr ⟨track,rfl,rfl⟩

def suffixes (arcs : List Arc) (i : Usize) := (arcs.map (·.part)).drop i.val

inductive Agenda (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part)
    (slots : List admission.aliases.Level) : List Job → List Part → Nat → Prop where
  | nil : Agenda g keep root slots [] [] 0
  | enter {q p title k label jobs ps n} :
      Seen g keep root ⟨q,p,title⟩ → Coded slots k p → Tagged g label title →
      Agenda g keep root slots jobs ps n →
      Agenda g keep root slots (.Enter ⟨q,k,label,0#usize⟩ :: jobs) (q::ps) (n+350)
  | more {y : Point} {p title names arcs jobs ps n} :
      Children g true y.part arcs → Owner g y.part names → Coded slots y.context p →
      Tagged g y.label title → (∀ c ∈ below p names title arcs, Seen g keep root c) →
      arcs.length ≤ Usize.max → Agenda g keep root slots jobs ps n →
      Agenda g keep root slots (.More y :: jobs) (suffixes arcs y.index ++ ps)
        (n + 1 + 351*(suffixes arcs y.index).length)

theorem Agenda.grow {slots'} (a : Agenda g keep root slots jobs ps n)
    (eq : ∃ ys, slots' = slots ++ ys) : Agenda g keep root slots' jobs ps n := by
  induction a with
  | nil => exact .nil
  | enter seen code tag _ ih => exact .enter seen (code.grow eq) tag ih
  | more kids owner code tag seen size _ ih => exact .more kids owner (code.grow eq) tag seen size ih

theorem Agenda.bound (a : Agenda g keep root slots jobs ps n) : jobs.length ≤ n := by
  induction a <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem empty_children {z : Size} {block : Bool} {s : host.Submission} {st p title}
    {width : Nat} (a : Ready z block s d root st keep R width)
    (seen : Seen s.arena keep root ⟨q,p,title⟩)
    (down : HostRules.Below s.arena keep ⟨q,p,title⟩ []) : destinations d q = [] := by
  have none {path names n arcs} (kids : Children s.arena true q arcs)
      (zero : below path names n arcs = []) : destinations d q = [] := by
    have eq := children_same kids (a.wd.table.read _ (seen.reached a.wd.table a.wd.here).2)
    have len : arcs.length = 0 := by simpa [below] using congrArg List.length zero
    rw [destinations,←eq,List.length_eq_zero_iff.mp len]
    rfl
  generalize eq : ([] : List Frame) = cs at down
  cases down with
  | body _ _ kids _ | expr kids | rows kids => exact none kids eq.symm
  | level get => simp [a.chart.levels] at get
  | waiting stored wait =>
    rw [a.wd.table.direct _ (List.mem_of_getElem? stored)] at wait
    contradiction
  | head => exact (reachable a seen).1.elim
  | @patterns i =>
    have kids := a.wd.table.read _ (seen.reached a.wd.table a.wd.here).2
    unfold destinations
    generalize d.children (.Patterns i) = arcs at kids ⊢
    cases kids with
    | patterns get =>
      rw [a.chart.patterns] at get
      have empty := List.mem_singleton.mp (List.mem_of_getElem? get)
      simp [empty]

theorem scheduled {z : Size} {block : Bool} {s : host.Submission} {st p title}
    {width : Nat} (a : Ready z block s d root st keep R width)
    {v u : Validation} (seen : Seen s.arena keep root ⟨q,p,title⟩)
    (todo : Agenda s.arena keep root v.chains.slots.val jobs ps n)
    (opened : Opened s.arena keep R v jobs ⟨q,p,title⟩ true u) :
    ∃ rest cost, Stack u.todo rest ∧
      Agenda s.arena keep root u.chains.slots.val rest (destinations d q ++ ps) cost ∧
      cost ≤ n + 1 + 351*(d.children q).length := by
  obtain ⟨cs,down,waits⟩ := opened.next rfl
  have more := todo.grow opened.grown
  generalize eq : (⟨q,p,title⟩ : Frame) = f at down waits
  cases waits with
  | nothing stack =>
    subst f
    rw [empty_children a seen down,List.nil_append]
    exact ⟨jobs,n,stack,more,by omega⟩
  | @children y p' names n' arcs part start code tag kids owner stack =>
    subst f
    simp only at part kids owner
    have here := (seen.reached a.wd.table a.wd.here).2
    have same := children_same kids (a.wd.table.read _ here)
    have zero : suffixes arcs y.index = destinations d q := by
      rw [suffixes,start,same]
      rfl
    have add := Agenda.more (y := y) (part.symm ▸ kids) (part.symm ▸ owner) code tag
      (fun c mem => seen.under down mem) (same ▸ a.wd.table.bounded _ here) more
    rw [zero] at add
    refine ⟨_,_,stack,add,?_⟩
    simp [destinations]

end RustM4.HostRules.DottedAdmission
