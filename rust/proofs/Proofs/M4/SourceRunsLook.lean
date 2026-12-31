import Proofs.M4.SourceRunsTexts
import Proofs.M4.SourceRunsCopies
import Proofs.M4.Iteration
import Relations.M4.Completion

/-! Checks on a result. A check is written over the extracted types, so the
command writes its copy too. When the copy of a check passes, the check
passes on the real result, and its lemma turns it into the wanted facts. -/

open Aeneas Aeneas.Std Result

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

section

variable {α β : Type}

def one (l : List α) : Result α :=
  match l with
  | [x] => ok x
  | _ => fail .panic

def nil (l : List α) : Result Unit :=
  match l with
  | [] => ok ()
  | _ => fail .panic

def two (l : List α) : Result (α × α) :=
  match l with
  | [x,y] => ok (x,y)
  | _ => fail .panic

def nth (v : alloc.vec.Vec α) (i : Usize) : Result α :=
  match v.val[i.val]? with
  | some x => ok x
  | none => fail .panic

def lone (v : alloc.vec.Vec α) : Result α := one v.val
def empty (v : alloc.vec.Vec α) : Result Unit := nil v.val
def pair (v : alloc.vec.Vec α) : Result (α × α) := two v.val

def given (o : Option α) : Result α :=
  match o with
  | some x => ok x
  | none => fail .panic

def absent (o : Option α) : Result Unit :=
  match o with
  | none => ok ()
  | some _ => fail .panic

theorem bind_iff {x : Result α} {f : α → Result β} {v : β} :
    Std.bind x f = ok v ↔ ∃ a, x = ok a ∧ f a = ok v :=
  ⟨returned,fun ⟨a,h,k⟩ => by rw [h]; simpa using k⟩

theorem ok_iff {x y : α} : (ok x : Result α) = ok y ↔ x = y :=
  ⟨fun h => Result.ok_injective h,fun h => by rw [h]⟩

theorem massert_iff {c : Prop} {i : Decidable c} {u : Unit} : massert c = ok u ↔ c := by
  unfold massert
  split
  · rename_i h; exact ⟨fun _ => h,fun _ => rfl⟩
  · rename_i h; exact ⟨fun k => absurd k fail_not_ok,fun k => absurd k h⟩

theorem one_iff {l : List α} {x : α} : one l = ok x ↔ l = [x] := by
  unfold one
  split
  · rename_i y; exact ⟨fun h => (by cases Result.ok_injective h; rfl),fun h => by cases h; rfl⟩
  · rename_i h; exact ⟨fun k => absurd k fail_not_ok,fun k => absurd k (h x)⟩

theorem nil_iff {l : List α} {u : Unit} : nil l = ok u ↔ l = [] := by
  unfold nil
  split
  · exact ⟨fun _ => rfl,fun _ => rfl⟩
  · rename_i h; exact ⟨fun k => absurd k fail_not_ok,fun k => absurd k h⟩

private theorem two_iff {l : List α} {p : α × α} : two l = ok p ↔ l = [p.1,p.2] := by
  unfold two
  split
  · rename_i y z
    exact ⟨fun h => (by cases Result.ok_injective h; rfl),fun h => by cases h; rfl⟩
  · rename_i h; exact ⟨fun k => absurd k fail_not_ok,fun k => absurd k (h p.1 p.2)⟩

theorem nth_iff {v : alloc.vec.Vec α} {i : Usize} {x : α} : nth v i = ok x ↔ v.val[i.val]? = some x := by
  unfold nth
  split
  · rename_i y h; rw [h]
    exact ⟨fun k => (by cases Result.ok_injective k; rfl),fun k => by cases k; rfl⟩
  · rename_i h; rw [h]; exact ⟨fun k => absurd k fail_not_ok,fun k => (by cases k)⟩

theorem lone_iff {v : alloc.vec.Vec α} {x : α} : lone v = ok x ↔ v.val = [x] := one_iff
theorem empty_iff {v : alloc.vec.Vec α} {u : Unit} : empty v = ok u ↔ v.val = [] := nil_iff
theorem pair_iff {v : alloc.vec.Vec α} {p : α × α} : pair v = ok p ↔ v.val = [p.1,p.2] := two_iff

theorem given_iff {o : Option α} {x : α} : given o = ok x ↔ o = some x := by
  cases o with
  | none => exact ⟨fun k => absurd k fail_not_ok,fun k => (by cases k)⟩
  | some y => exact ⟨fun k => (by cases Result.ok_injective k; rfl),fun k => by cases k; rfl⟩

theorem absent_iff {o : Option α} {u : Unit} : absent o = ok u ↔ o = none := by
  cases o with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some y => exact ⟨fun k => absurd k fail_not_ok,fun k => (by cases k)⟩

end

def sources (a : Analysis) : diagnostics.Notices := a.document.diagnostics
def notices (a : Analysis) : reports.Reports := a.reports

end Look

/-! ## Copies of the reading steps -/

section

variable {α' α : Type}

noncomputable def one' (l : List α') : Option α' :=
  @List.rec α' (fun _ => Option α') none
    (fun x l _ => @List.rec α' (fun _ => Option α') (some x) (fun _ _ _ => none) l) l
noncomputable def nil' (l : List α') : Option Unit :=
  @List.rec α' (fun _ => Option Unit) (some ()) (fun _ _ _ => none) l
noncomputable def two' (l : List α') : Option (α' × α') :=
  @List.rec α' (fun _ => Option (α' × α')) none
    (fun x l _ => @List.rec α' (fun _ => Option (α' × α')) none
      (fun y l _ => @List.rec α' (fun _ => Option (α' × α')) (some (x,y)) (fun _ _ _ => none) l) l) l

end

private theorem one_same (α' α : Type) (R : α' → α → Prop) (l' : List α') (l : List α) (h : Items R l' l) :
    Runs R (one' l') (Look.one l) := by
  cases h with
  | nil => exact runs_none R _
  | cons a' a h l' l t =>
    cases t with
    | nil => exact runs_ok R _ _ h
    | cons => exact runs_none R _

private theorem nil_same (α' α : Type) (R : α' → α → Prop) (l' : List α') (l : List α) (h : Items R l' l) :
    Runs Eq (nil' l') (Look.nil l) := by
  cases h with
  | nil => exact runs_ok Eq _ _ rfl
  | cons => exact runs_none Eq _

private theorem two_same (α' α : Type) (R : α' → α → Prop) (l' : List α') (l : List α) (h : Items R l' l) :
    Runs (Pair R R) (two' l') (Look.two l) := by
  cases h with
  | nil => exact runs_none _ _
  | cons a' a h l' l t =>
    cases t with
    | nil => exact runs_none _ _
    | cons b' b k m' m t =>
      cases t with
      | nil => exact runs_ok _ _ _ (.mk _ _ h _ _ k)
      | cons => exact runs_none _ _

private theorem lone_same (α' α : Type) (R : α' → α → Prop) (v' : Vect α') (v : alloc.vec.Vec α)
    (h : Vec R v' v) :
    Runs R (one' v'.items) (Look.lone v) := one_same _ _ R _ _ (Lists.items h)
private theorem empty_same (α' α : Type) (R : α' → α → Prop) (v' : Vect α') (v : alloc.vec.Vec α)
    (h : Vec R v' v) :
    Runs Eq (nil' v'.items) (Look.empty v) := nil_same _ _ R _ _ (Lists.items h)
private theorem pair_same (α' α : Type) (R : α' → α → Prop) (v' : Vect α') (v : alloc.vec.Vec α)
    (h : Vec R v' v) :
    Runs (Pair R R) (two' v'.items) (Look.pair v) := two_same _ _ R _ _ (Lists.items h)

private theorem nth_same (α' α : Type) (R : α' → α → Prop) (v' : Vect α') (v : alloc.vec.Vec α)
    (h : Vec R v' v)
    (i' : Nat) (i : Usize) (k : Num i' i) : Runs R (v'.get i') (Look.nth v i) := by
  intro a' e
  cases k
  have := Lists.get h i.val
  rw [e] at this
  unfold Look.nth
  generalize v.val[i.val]? = o at this ⊢
  cases this with
  | some _ a r => exact ⟨a,rfl,r⟩

end RustM4.SourceRuns

copy_given RustM4.SourceRuns.Look.one same := RustM4.SourceRuns.one_same
copy_given RustM4.SourceRuns.Look.nil same := RustM4.SourceRuns.nil_same
copy_given RustM4.SourceRuns.Look.two same := RustM4.SourceRuns.two_same
copy_given RustM4.SourceRuns.Look.lone same := RustM4.SourceRuns.lone_same
copy_given RustM4.SourceRuns.Look.empty same := RustM4.SourceRuns.empty_same
copy_given RustM4.SourceRuns.Look.pair same := RustM4.SourceRuns.pair_same
copy_given RustM4.SourceRuns.Look.nth same := RustM4.SourceRuns.nth_same

copy_runs RustM4.SourceRuns.Look.sources RustM4.SourceRuns.Look.notices RustM4.SourceRuns.Look.given
  RustM4.SourceRuns.Look.absent

namespace RustM4.SourceRuns

open katlang_kernel

/-! ## Runs for every capacity -/

/-- An unknown number that breaks the claim if any number does. The kernel can carry it as a
closed term. -/
theorem every {Q : Nat → Prop} (h : Q (Classical.epsilon fun c => ¬ Q c)) (c : Nat) : Q c :=
  Classical.byContradiction fun k => Classical.epsilon_spec (p := fun c => ¬ Q c) ⟨c,k⟩ h

open Lean Elab Tactic Meta in
/-- Close an equation by computation and leave the check to the kernel. -/
elab "by_running" : tactic => do
  let g ← getMainGoal
  let mut t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Eq do
    let some u ← delta? t | throwError "not an equation"
    t := u.headBeta
  let some (α,_,b) := t.eq? | throwError "not an equation"
  g.assign (mkApp2 (.const ``Eq.refl [← getLevel α]) α b)

/-- What a check sees: the copied result with its three histories. -/
abbrev Check' (β : Type) := KernelRuns.Analysis → List KernelRuns.diagnostics.Diagnostic →
  List KernelRuns.diagnostics.Diagnostic → List KernelRuns.reports.Notice → Option β
abbrev Check (β : Type) := Analysis → List diagnostics.Diagnostic → List diagnostics.Diagnostic →
  List reports.Notice → Result β

/-- Pass a result through a check. The two capacities stay open. -/
noncomputable def seen {β : Type} (r : Option KernelRuns.Analysis) (t : Check' β) : Option (Nat × Nat) :=
  @Option.rec _ (fun _ => Option (Nat × Nat)) none (fun a =>
    @Option.rec _ (fun _ => Option (Nat × Nat)) none
      (fun _ => some ((KernelRuns.Look.sources a).capacity,(KernelRuns.Look.notices a).capacity))
      (t a (KernelRuns.Look.sources a).history.reverse (KernelRuns.Look.notices a).early.reverse (KernelRuns.Look.notices a).late.reverse)) r

/-- A check and its copy agree. -/
def Agrees {β' β : Type} (R : β' → β → Prop) (t' : Check' β') (t : Check β) : Prop :=
  ∀ a' a, KernelRuns.Analysis.same a' a →
  ∀ d' d, Items KernelRuns.diagnostics.Diagnostic.same d' d →
  ∀ e' e, Items KernelRuns.diagnostics.Diagnostic.same e' e →
  ∀ l' l, Items KernelRuns.reports.Notice.same l' l → Runs R (t' a' d' e' l') (t a d e l)

/-- The histories behind a result, with the check on them. -/
def Shown {β : Type} (a : Analysis) (cap : Nat) (t : Check β) (y : β) : Prop :=
  ∃ ds es ls, RustM3.Retains a.document.diagnostics ds (min cap 1000) ∧
    Reporting.Summary a.reports es ls (min cap 1000) ∧ t a ds es ls = .ok y

theorem seen_same {β' β : Type} {R : β' → β → Prop} {r' : Option KernelRuns.Analysis} {r : Result Analysis}
    (h : Runs KernelRuns.Analysis.same r' r) {t' : Check' β'} {t : Check β} (k : Agrees R t' t) {cap : Nat}
    (run : seen r' t' = some (least cap 1000,least cap 1000)) :
    ∃ a y, r = .ok a ∧ Shown a cap t y := by
  unfold seen at run
  cases r' with
  | none => cases run
  | some a' =>
    obtain ⟨a,e,s⟩ := h a' rfl
    obtain ⟨ds,kd⟩ := KernelRuns.Look.sources.same _ _ s
    obtain ⟨es,ls,kr⟩ := KernelRuns.Look.notices.same _ _ s
    have go := k a' a s _ _ kd.history _ _ kr.early _ _ kr.late
    change @Option.rec _ (fun _ => Option (Nat × Nat)) none _ (t' a' _ _ _) = _ at run
    cases c : t' a' (KernelRuns.Look.sources a').history.reverse (KernelRuns.Look.notices a').early.reverse
        (KernelRuns.Look.notices a').late.reverse with
    | none => rw [c] at run; cases run
    | some y' =>
      rw [c] at run
      obtain ⟨y,ey,_⟩ := go y' c
      have run : some ((KernelRuns.Look.sources a').capacity,(KernelRuns.Look.notices a').capacity) =
        some (least cap 1000,least cap 1000) := run
      injection run with run
      injection run with c1 c2
      refine ⟨a,y,e,ds,es,ls,?_,?_,ey⟩
      · rw [← least_eq,← c1]; exact kd.retains
      · rw [← least_eq,← c2]; exact kr.summary

/-! ## Texts as arguments -/

/-- The submitted slice with these units. -/
theorem submitted {s : String} {l : List Nat} (h : Spelled s l) (small : l.length ≤ 4294967295) :
    ∃ t : RustM3.Units, t.val = RustM2.Encoding.units s ∧ Slc Num (Vect.of l) t := by
  have len : (RustM2.Encoding.units s).length = l.length := by rw [← h,List.length_map]
  have room : (RustM2.Encoding.units s).length ≤ Usize.max := by
    rw [len]
    rcases System.Platform.numBits_eq with w | w <;> simp [Usize.max,Usize.numBits,w] <;> omega
  refine ⟨Slice.from _ room,Slice.from_val _ _,?_⟩
  change Lists Num _ (Slice.from _ room).val
  rw [Slice.from_val]; exact Lists.of h.nums

/-- The stored vector with these units. -/
theorem stored {s : String} {l : List Nat} (h : Spelled s l) (small : l.length ≤ 4294967295) :
    ∃ t : alloc.vec.Vec U16, t.val = RustM2.Encoding.units s ∧ Vec Num (Vect.of l) t := by
  obtain ⟨t,e,k⟩ := submitted h small
  refine ⟨alloc.vec.Vec.from t.val t.property,alloc.vec.Vec.from_val _ _ |>.trans e,?_⟩
  change Lists Num _ (alloc.vec.Vec.from t.val t.property).val
  rw [alloc.vec.Vec.from_val]; exact k

end RustM4.SourceRuns
