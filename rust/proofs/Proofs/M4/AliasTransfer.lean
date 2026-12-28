import Proofs.M4.AliasAgreement

/-! Successful alias chains transfer across agreeing lexical paths.
A cycle is always reported where it is encountered, never memoized. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

variable {g : graph.Graph} {keep : graph.Instance → Bool} {V : Part → Prop} {free : Uses}
  {p q : Path} {i : graph.Instance} {x y : Option Place}

theorem Correspond.memberStep (r : Reach g keep V free)
    (matchAt : Correspond V (Agree g V free) x y) (n : graph.Name) :
    Correspond V (Agree g V free) (x.bind fun a => member g keep a n)
      (y.bind fun b => member g keep b n) := by
  rcases x with _|⟨i,p⟩ <;> rcases y with _|⟨j,q⟩
  · exact trivial
  · exact False.elim matchAt
  · exact False.elim matchAt
  simp only [Correspond] at matchAt
  obtain ⟨rfl,same|⟨known,h⟩⟩ := matchAt
  · subst q
    exact .refl _
  simp only [Option.bind_some,member]
  cases get : declared g i n with
  | none => exact trivial
  | some l =>
    obtain ⟨there,uses⟩ := r.member known get
    exact ⟨rfl,.inr ⟨there,h.child r known uses⟩⟩

theorem Correspond.path (r : Reach g keep V free) (matchAt : Correspond V (Agree g V free) x y)
    (ns : List graph.Name) :
    Correspond V (Agree g V free) (x.bind (follow g keep ns)) (y.bind (follow g keep ns)) := by
  induction ns generalizing x y with
  | nil => simpa [follow] using matchAt
  | cons n ns ih =>
    simpa [Option.bind_assoc,follow] using ih (matchAt.memberStep r n)

theorem Correspond.finish (r : Correspond V (Agree g V free) x y) :
    Correspond V (Agree g V free) (x.map fun a => ⟨a.id,outside g a.id a.path⟩)
      (y.map fun b => ⟨b.id,outside g b.id b.path⟩) := by
  rcases x with _|⟨i,p⟩ <;> rcases y with _|⟨j,q⟩
  · exact trivial
  · exact False.elim r
  · exact False.elim r
  simp only [Correspond] at r
  obtain ⟨rfl,same|⟨known,h⟩⟩ := r
  · subst q
    exact .refl _
  exact ⟨rfl,.inr ⟨known,h.reset⟩⟩

/-- A lexical lookup can only select a property in the submitted
arena. If no property with the read name carries an alias, every
successful lookup ends the chain, in every context. -/
theorem lexical_terminal {n : graph.Name} (no : ¬ Regions.MayContinue g n)
    {a : Place} (found : lexical g n p = some a) : target g a.id = none := by
  induction p with
  | nil => simp [lexical] at found
  | cons i p ih =>
    rw [lexical] at found
    cases hit : declared g i n with
    | none =>
      rw [hit] at found
      exact ih found
    | some j =>
      rw [hit] at found
      cases found
      simp only [declared] at hit
      cases get : body g i with
      | none => simp [get] at hit
      | some b =>
        rw [get,Option.bind_some] at hit
        split at hit
        · cases hit
        obtain ⟨v,mem,selected⟩ := List.exists_of_findSome?_eq_some hit
        obtain ⟨m,_,read⟩ := List.mem_filterMap.mp mem
        split at selected
        · rename_i eq
          cases Option.some.inj selected
          by_contra active
          exact no ⟨v,List.mem_of_getElem? read,eq,Option.isSome_iff_ne_none.mpr active⟩
        · cases selected

theorem Denotes.move (r : Reach g keep V free) (here : V (.Body i))
    (h : Agree g V free (.Body i) p q) {t : graph.Node} (tar : target g i = some t)
    (den : Denotes g keep (inside g keep i p) t x) :
    ∃ y, Denotes g keep (inside g keep i q) t y ∧
      (Correspond V (Agree g V free) x y ∨ Rests g keep y) := by
  by_cases terminal : ∃ n e, g.nodes.val[t.val]? = some e ∧ e.term = .Read n ∧
      ¬ Regions.MayContinue g n
  · obtain ⟨n,e,get,form,no⟩ := terminal
    have head : Spine g t t [] := .head get (by simp [form])
    refine ⟨_,.path head get,.inr ?_⟩
    simp only [form,origin]
    cases hit : lexical g n (inside g keep i q) with
    | none => exact .left
    | some a => exact .ends (lexical_terminal (a := a) no hit)
  cases den with
  | @path h' ns e path get =>
    refine ⟨_,.path path get,.inl (.finish (.path r ?_ ns))⟩
    cases shape : e.term
    case Read n =>
      have need : Regions.Needs g t n := by
        intro a read eq
        exact Classical.byContradiction fun no => terminal ⟨n,a,read,eq,no⟩
      exact .allDepths fun k => h.inner r here k n
        (r.own here tar ⟨h',ns,e,path,get,shape⟩ need)
    case Block j =>
      obtain ⟨there,uses⟩ := r.block here tar path get shape
      simp only [origin]
      split
      · exact trivial
      exact ⟨rfl,.inr ⟨there,h.child r here uses⟩⟩
    all_goals exact trivial

theorem Chain.rests {seen last out} (h : Chain g keep seen last x out)
    (calm : out = none) (start : last = none → seen = []) : Rests g keep x := by
  induction h with
  | left => exact .left
  | ends no => exact .ends no
  | back _ mem => rw [start calm] at mem; cases mem
  | hop tar _ den _ ih => exact .hop tar den (ih calm (by simp))

theorem Rests.move (r : Reach g keep V free) (rests : Rests g keep x)
    (same : Correspond V (Agree g V free) x y) : Rests g keep y := by
  induction rests generalizing y with
  | left =>
    cases y with
    | none => exact .left
    | some => exact False.elim same
  | @ends a no =>
    rcases y with _|b
    · exact False.elim same
    have eq : a.id = b.id := (show a.id = b.id ∧ _ from same).1
    exact .ends (eq ▸ no)
  | @hop a t next tar den rest ih =>
    rcases y with _|b
    · exact False.elim same
    rcases a with ⟨i,p⟩
    rcases b with ⟨j,q⟩
    simp only [Correspond] at same
    obtain ⟨rfl,eq|⟨here,h⟩⟩ := same
    · subst q
      exact .hop tar den rest
    obtain ⟨y,step,rel⟩ := den.move r here h tar
    exact .hop tar step (rel.elim ih id)

theorem Chain.move (r : Reach g keep V free) (here : V (.Body i))
    (h : Agree g V free (.Body i) p q)
    (ch : Chain g keep [] none (some ⟨i,outside g i p⟩) none) :
    Chain g keep [] none (some ⟨i,outside g i q⟩) none := by
  have pair : Correspond V (Agree g V free) (some ⟨i,outside g i p⟩)
      (some ⟨i,outside g i q⟩) := ⟨rfl,.inr ⟨here,h.reset⟩⟩
  exact ((ch.rests rfl (fun _ => rfl)).move r pair).chain _ _ .nil

end RustM4.HostRules
