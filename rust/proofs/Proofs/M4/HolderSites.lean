import Proofs.M4.HolderTasks

/-! Prove the physical origin of every hoisted block while the builder
updates individual levels and sites. A shared node retains the site
of its first visit. Only a new node can schedule another block. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s t : scope.Scopes} {p : prelude.Prelude}

def Keeps (s t : scope.Scopes) : Prop :=
  ∀ (i : Nat) q, s.sites.val[i]? = some (some q) → t.sites.val[i]? = some (some q)

private theorem moveSite (same : Keeps s t) {i id} (site : Site g s i id) :
    Site g t i id := by
  obtain ⟨q,get,hit⟩ := site
  exact ⟨q,same _ _ get,hit⟩

private theorem moveTask (same : Keeps s t) {j} (ok : Sound g s j) : Sound g t j := by
  cases j with
  | Enter e => exact ⟨ok.1,fun i k => moveSite same (ok.2 i k)⟩
  | Visit | Children => exact ok

def Valid (g : graph.Graph) (s : scope.Scopes) (i : Nat)
    (ingress : Option scope.Ingress) (parent : Option graph.Instance) : Prop :=
  (Holder g i → ingress = none ∧ parent = none) ∧
  (∀ p, parent = some p → ¬ Holder g p.val) ∧
  ∀ n, ingress = some (.Block n) → ∀ b, g.bodies.val[i]? = some b →
    b.module = none → ∃ p, parent = some p ∧ Site g s n p

def Good (g : graph.Graph) (s : scope.Scopes) (ls : List scope.Level) : Prop :=
  ∀ (i : Nat) l, ls[i]? = some l → Valid g s i l.ingress l.parent

private theorem moveLevels (same : Keeps s t) {ls} (ok : Good g s ls) :
    Good g t ls := by
  intro i l read
  obtain ⟨free,out,block⟩ := ok _ _ read
  refine ⟨free,out,?_⟩
  intro n kind b atB normal
  obtain ⟨id,up,site⟩ := block n kind b atB normal
  exact ⟨id,up,moveSite same site⟩

private theorem store {ls i} (ok : Good g s ls) (l : scope.Level)
    (written : Valid g s i l.ingress l.parent) : Good g s (ls.set i l) := by
  intro j x read
  by_cases eq : i = j
  · subst j
    have inside := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.length_set] at inside
    rw [List.getElem?_set_self inside] at read
    cases Option.some.inj read
    exact written
  rw [List.getElem?_set_ne eq] at read
  exact ok _ _ read

private theorem emptyAt {i} : Valid g s i none none :=
  ⟨fun _ => ⟨rfl,rfl⟩,by simp,by simp⟩

theorem initial {base math} (start : Initial s g p base math)
    (baseFree : ¬Holder g p.owner.val) (mathFree : ¬Holder g p.math.val) :
    Good g s s.levels.val := by
  obtain ⟨l,u,v,_,up,off,_,_,put⟩ := start.levels
  rw [put]
  refine store (store ?_ _ ?_) _ ?_
  · intro i x read
    rw [List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp read).choose,
      List.getElem_replicate] at read
    cases Option.some.inj read
    rw [off,up]
    exact emptyAt
  · exact ⟨fun h => False.elim (baseFree h),(fun _ h => by cases h),fun _ h => by cases h⟩
  exact ⟨fun h => False.elim (mathFree h),fun _ h => by cases h; exact baseFree,
    fun _ h => by cases h⟩

def Active (g : graph.Graph) (s : scope.Scopes) (xs : Jobs) : Prop :=
  Good g s s.levels.val ∧ ∀ j ∈ xs, Sound g s j

private theorem enter {e a l outer ts jobs}
    (current : Good g s s.levels.val) (task : Sound g s (.Enter e))
    (fresh : Fresh g s e a l outer ts) (placed : hasParent s (Ownership.lexical p e a))
    (registered : Enrolled g p s e a l outer t jobs) :
    Good g t t.levels.val := by
  obtain ⟨par,get,on⟩ := placed
  have outside : ¬Holder g (Ownership.lexical p e a).val := fun h =>
    on ((current _ _ get).1 h).1
  obtain ⟨_,_,_,_,_,set,_⟩ := registered.placed
  have same : Keeps s t := by intro i q read; rwa [registered.sites]
  have prior := moveLevels same current
  rw [set]
  refine store (store prior _ ?_) _ (prior _ outer fresh.ancestor)
  refine ⟨fun h => False.elim (task.1 h),fun _ eq => by cases eq; exact outside,?_⟩
  intro n ing b atB normal
  cases Option.some.inj (fresh.body.symm.trans atB)
  refine ⟨Ownership.lexical p e a,rfl,?_⟩
  simp only [Ownership.lexical,normal,Option.isSome_none,Bool.false_eq_true,ite_false]
  exact moveSite same (task.2 n (Option.some.inj ing))

private theorem attach {n : graph.Node} {r l} (seen : s.sites.val[n.val]? = some none)
    (record : Attached s n r l t) : Keeps s t ∧ t.sites.val[n.val]? = some (some r) := by
  constructor
  · intro j q get
    have ne : n.val ≠ j := by rintro rfl; cases seen.symm.trans get
    rwa [record.sites,List.getElem?_set_ne ne]
  rw [record.sites,List.getElem?_set_self (List.getElem?_eq_some_iff.mp seen).choose]

theorem event (data : Addresses g) {x ts us}
    (prior : Active g s (x :: ts)) (step : Event g p s ts x t us) : Active g t us := by
  obtain ⟨ok,all⟩ := prior
  rw [List.forall_mem_cons] at all
  obtain ⟨first,rest⟩ := all
  cases step with
  | shared | present | last => exact ⟨ok,rest⟩
  | openLevel slot placed reg =>
    refine ⟨enter ok first slot placed reg,?_⟩
    obtain ⟨_,_,_,_,_,_,write,jobs⟩ := reg.placed
    intro j hit
    rcases List.mem_append.mp hit with now | later
    · exact scheduled data slot.body write jobs _ now
    exact moveTask (by intro i q read; rwa [reg.sites]) (rest j later)
  | occurrence read opened here bound record =>
    obtain ⟨same,seen⟩ := attach opened record
    constructor
    · obtain ⟨_,_,set⟩ := record.levels
      have prior := moveLevels same ok
      rw [set]
      have original := prior _ _ here
      exact store prior _ original
    rw [List.forall_mem_cons]
    exact ⟨continued data read first bound seen,fun j hit => moveTask same (rest j hit)⟩
  | child =>
    refine ⟨ok,?_⟩
    rw [List.forall_mem_cons,List.forall_mem_cons]
    exact ⟨first,first,rest⟩

theorem path (data : Addresses g) {xs ys} (start : Active g s xs)
    (steps : Prefix g p s xs t ys) : Active g t ys := by
  induction steps with
  | refl => exact start
  | next _ step ih => exact event data ih step

end RustM4.Access.Placement
