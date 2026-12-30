import Proofs.M4.ExtentKeys
import Proofs.M4.RootPromote

/-! The first extension builds a summary at every physical body handle.
The scope order controls the census and publication only. The proof uses
the extracted kernel and the pinned Aeneas vector and slice models. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel «structure» Access.Root

namespace SourceBranchSummary

open Ownership Ownership.Settlement RustM2

/-- The successful call supplies the level read. The branch kind alone
then rules out the alias row, regardless of what was written there. -/
private theorem branch {g s j b y} (read : graph.Graph.body g j = .ok b)
    (kind : b.kind = .Branch) (made : Summary.new g s j = .ok y) :
    y.row = none ∧ y.link = .Calculation := by
  delta Summary.new at made
  obtain ⟨row,pick,made⟩ := returned made
  delta lone_row at pick
  rw [read,bind_ok] at pick
  obtain ⟨_,_,pick⟩ := returned pick
  simp only [kind,bind_ok,Bool.false_eq_true,↓reduceIte] at pick
  cases Result.ok_injective pick
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,
    ↓reduceIte,bind_ok,read,kind] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact ⟨rfl,rfl⟩

private def Built (g : graph.Graph) (s : scope.Scopes) (v : Vec Summary) : Prop :=
  ∀ (j : graph.Instance) y, v.val[j.val]? = some y → Summary.new g s j = .ok y

private theorem grow (g : graph.Graph) (s : scope.Scopes) :
    ∀ v, Built g s v → Returns (fun p => Built g s p.1) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, Built g s v → Returns (fun p => Built g s p.1) (loop v))
  · frame_admissible
  · intro loop ih v h p run
    dsimp only at run
    split at run
    · obtain ⟨a,made,run⟩ := returned run
      obtain ⟨w,add,run⟩ := returned run
      refine ih w ?_ p run
      intro j y hit
      rw [appended add] at hit
      by_cases old : j.val < v.val.length
      · exact h j y (by rwa [List.getElem?_append_left old] at hit)
      have bound := (List.getElem?_eq_some_iff.mp hit).choose
      simp only [List.length_append,List.length_singleton] at bound
      have last : j.val = v.val.length := by omega
      rw [last,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at hit
      cases Option.some.inj hit
      have index : j = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by simpa using last)
      rwa [index]
    cases Result.ok_injective run
    exact h

/- The census writes separate indexes. Its two duplicate passes, arm
names and candidate reads all preserve the entire summary vector. -/
private def Keeps (v : Vec Summary) (f : Facts) : Prop := f.summaries = v

variable {v : Vec Summary}

private theorem recover (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance)
    (ps : Vec graph.Member) :
    ∀ x flag i, Keeps v x → Returns (fun p => Keeps v p.1)
      (Facts.duplicates_loop0 x g s id ps flag i) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s id ps
    (motive := fun loop => ∀ x flag i, Keeps v x → Returns (fun p => Keeps v p.1) (loop x flag i))
  · frame_admissible
  · intro loop ih x flag i h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem offered (g : graph.Graph) (id : graph.Instance) :
    ∀ it x, Keeps v x → Returns (Keeps v) (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Keeps v x → Returns (Keeps v) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem arm (g : graph.Graph) (family : graph.Instance) :
    ∀ it x, Keeps v x → Returns (Keeps v) (Facts.census_loop it x g family) := by
  apply Facts.census_loop.fixpoint_induct g family
    (motive := fun loop => ∀ it x, Keeps v x → Returns (Keeps v) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem candidates (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Keeps v x → Returns (Keeps v) (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Keeps v x → Returns (Keeps v) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem census {g s id x y} (h : Keeps v x) (run : Facts.census x g s id = .ok y) :
    Keeps v y := by
  rw [Facts.census] at run
  obtain ⟨t,dups,run⟩ := returned run
  have kept : Keeps v t := by
    rw [Facts.duplicates] at dups
    obtain ⟨a,_,dups⟩ := returned dups
    obtain ⟨⟨w,j,flag⟩,scan,dups⟩ := returned dups
    have prior : Keeps v w := recover g s id a.properties _ _ _ h _ scan
    cases flag
    · cases Result.ok_injective dups
      exact prior
    obtain ⟨_,_,dups⟩ := returned dups
    exact offered g j _ _ prior _ dups
  obtain ⟨l,_,run⟩ := returned run
  generalize l.ingress = tag at run
  cases tag
  case' some k =>
    cases k
    case' Arm family _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨w,step,run⟩ := returned run
      have after : Keeps v w := arm g family _ _ kept _ step
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · rw [Facts.collect_candidates] at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact candidates g s id _ _ (by assumption) _ run
    cases Result.ok_injective run
    assumption

private theorem declarations (g : graph.Graph) (s : scope.Scopes) (id : graph.Instance) :
    ∀ it x, Keeps v x → Returns (Keeps v) (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Keeps v x → Returns (Keeps v) (loop it x))
  · frame_admissible
  · intro loop ih it x h
    dsimp only
    repeat' first | (apply ih; exact h) | root_step

private theorem publish {g s id x y} (h : Keeps v x) (run : Facts.publish x g s id = .ok y) :
    Keeps v y := by
  rw [Facts.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact declarations g s id _ _ h _ run

private theorem order (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Keeps v x → Returns (Keeps v)
      (Facts.extend_loop2 it x g.levels g.next_identity g.names g.nodes g.rows g.links
        g.patterns g.bodies g.members s.levels s.order s.earlier s.start s.regions s.unused
        s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads 0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members s.levels s.order s.earlier s.start s.regions s.unused
    s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads 0#usize
    (motive := fun loop => ∀ it x, Keeps v x → Returns (Keeps v) (loop it x))
  · frame_admissible
  · intro loop ih it x h y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      have fresh : ¬id < 0#usize := by simp [UScalar.lt_equiv]
      obtain ⟨_,refresh,run⟩ := returned run
      rw [ite_eq_right fresh] at refresh
      cases Result.ok_injective refresh
      obtain ⟨_,record,run⟩ := returned run
      obtain ⟨_,post,run⟩ := returned run
      exact ih _ _ (publish (census h record) post) _ run

private theorem initial {g s p f u} (init : Facts.empty p = .ok f)
    (run : Facts.extend f g s = .ok u) : Built g s u.summaries := by
  have empty := (Lookup.Census.Keys.fresh init).size
  have zero : alloc.vec.Vec.len f.summaries = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at run
  obtain ⟨⟨v,levels,next,names,nodes,rows,links,patterns,bodies,members⟩,place,run⟩ := returned run
  let arena : graph.Graph := ⟨levels,next,names,nodes,rows,links,patterns,bodies,members⟩
  have start : Built g s f.summaries := by simp [Built,List.length_eq_zero_iff.mp empty]
  have table : Built g s v := grow g s _ start _ place
  obtain ⟨refs,_,run⟩ := returned run
  obtain ⟨offers,_,run⟩ := returned run
  let before := {f with summaries := v, references := refs, settled := false, offers := offers}
  have installed : Keeps v before := rfl
  simp only [zero,ite_true] at run
  obtain ⟨x,both,run⟩ := returned run
  obtain ⟨_,top,math⟩ := returned both
  have seen : Keeps v x := publish (publish installed top) math
  obtain ⟨_,_,run⟩ := returned run
  have same : u.summaries = v := order arena s _ _ seen _ run
  rwa [same]

end SourceBranchSummary

/-- Every branch has a calculation at its own handle after the initial
extension, including bodies absent from the scope order. -/
theorem source_branch_summary {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
    {f u : «structure».Facts}
    (init : «structure».Facts.empty p = .ok f)
    (run : «structure».Facts.extend f g s = .ok u) :
    ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b →
      b.kind = .Branch → ∀ y, u.summary j = .ok y →
        y.row = none ∧ y.link = .Calculation := by
  intro j b read kind y get
  have hit : u.summaries.val[j.val]? = some y := by
    delta Facts.summary at get
    cases found : u.summaries.val[j.val]? <;> simp [fetch,found] at get ⊢
    exact get
  exact SourceBranchSummary.branch ((Admit.body_iff ..).mpr read) kind
    (SourceBranchSummary.initial init run j y hit)

end RustM4.SourceAdmission
