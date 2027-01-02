import Proofs.M4.PhysicalOrder
import Proofs.M4.OriginQueries

/-! Address facts for the physical holder of a deconstruction. The
task carrying an assignment row has a lexical owner and a possibly
different container. A block reached under that row must retain both. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}

/-- Local facts about unrewritten graph addresses. In particular every
member appears under the owner it names. No visit order is supplied. -/
structure Addresses (g : graph.Graph) : Prop where
  properties : ∀ (i : graph.Instance) a m v, g.bodies.val[i.val]? = some a →
    m ∈ a.properties.val → g.members.val[m.val]? = some v → v.owner = i
  arms : ∀ a ∈ g.bodies.val, ∀ b ∈ a.arms.val, ¬ Holder g b.body.val
  blocks : ∀ x ∈ g.nodes.val, ∀ i, x.term = .Block i → ¬ Holder g i.val

def Container (g : graph.Graph) (id child : graph.Instance) : Prop :=
  child = id ∨ Writer g child.val id

def Site (g : graph.Graph) (s : scope.Scopes) (n : graph.Node) (owner : graph.Instance) : Prop :=
  ∃ q, s.sites.val[n.val]? = some (some q) ∧ q.owner = owner ∧ Container g owner q.container

def Sound (g : graph.Graph) (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => ¬Holder g e.body.val ∧ ∀ n, e.ingress = .Block n → Site g s n e.parent
  | .Visit _ r | .Children _ r _ => Container g r.owner r.container

private theorem sequence {owner i xs j} (serial : Consecutive owner i xs j) :
    ∀ x ∈ j, x.container = owner := by
  induction serial with
  | endAt => simp
  | next _ ih =>
    intro x hit
    rcases List.mem_cons.mp hit with rfl | mem
    · rfl
    exact ih x mem

private theorem woven (data : Addresses g) {owner nodes ms i j rows}
    (write : Woven g owner nodes ms i j rows)
    {a} (get : g.bodies.val[owner.val]? = some a) (part : ms ⊆ a.properties.val) :
    ∀ x ∈ rows, Container g owner x.container := by
  induction write with
  | nil => simp
  | skip _ _ _ _ ih => exact ih (fun _ hit => part (List.mem_cons_of_mem _ hit))
  | @holder m v b tail k stop n before rhs after prop body tag _ serial _ ih =>
    intro x hit
    simp only [List.mem_append] at hit
    rcases hit with (first | assignmentRow) | rest
    · exact .inl (sequence serial x first)
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp assignmentRow
      have held : Holder g v.body.val := by
        cases eq : b.assignment with
        | none => simp [beforeAssignment,eq] at tag
        | some kind =>
          cases kind <;> simp [beforeAssignment,eq] at tag
          exact ⟨before,by simp [body,eq,tag]⟩
      exact .inr ⟨held,v,List.mem_of_getElem? prop,rfl,
        data.properties owner a m v get (part (by simp)) prop⟩
    exact ih (fun _ mem => part (List.mem_cons_of_mem _ mem)) x rest

theorem written (data : Addresses g) {owner rows} (write : Written g owner rows) :
    ∀ x ∈ rows, Container g owner x.container := by
  obtain ⟨_,_,_,_,_,get,_,early,late,rfl⟩ := write
  intro x hit
  rcases List.mem_append.mp hit with first | last
  · exact woven data early get (by exact fun _ h => h) x first
  exact .inl (sequence late x last)

private theorem ordinaryTask {id m task}
    (get : propertyTask g id m = some task) : Sound g s task := by
  unfold propertyTask at get
  obtain ⟨v,_,get⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨b,body,get⟩ := Option.bind_eq_some_iff.mp get
  split at get
  · contradiction
  rename_i clear
  cases Option.some.inj get
  refine ⟨?_,fun _ h => by cases h⟩
  rintro ⟨k,assignment⟩
  rw [body,Option.bind_some] at assignment
  simp [beforeAssignment,assignment] at clear

private theorem branched (data : Addresses g) {e : scope.Entry} {a work}
    (get : g.bodies.val[e.body.val]? = some a)
    (arm : BranchTasks e.body e.parent a.arms.val work) :
    ∀ task ∈ work, Sound g s task := by
  intro task mem
  obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
  have bound := (List.getElem?_eq_some_iff.mp atI).choose
  rw [arm.1] at bound
  have high := lt_of_lt_of_le bound a.arms.property
  let k := Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at high ⊢; omega)
  have read := arm.2 k _ (List.getElem?_eq_getElem bound)
  cases Option.some.inj (read.symm.trans atI)
  exact ⟨data.arms _ (List.mem_of_getElem? get) _ (List.getElem_mem bound),fun _ h => by cases h⟩

theorem scheduled (data : Addresses g) {e : scope.Entry} {a work rows}
    (get : g.bodies.val[e.body.val]? = some a) (write : Written g e.body rows)
    (picked : adopted g e rows a work) : ∀ task ∈ work, Sound g s task := by
  unfold adopted at picked
  split at picked
  · exact branched data get picked
  obtain ⟨_,_,rfl⟩ := picked
  intro task mem
  simp only [orderTasks,List.mem_append] at mem
  rcases mem with (opened | property) | out
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp opened
    exact Or.inl rfl
  · obtain ⟨_,_,call⟩ := List.mem_filterMap.mp property
    exact ordinaryTask call
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp out
  exact written data write _ hit

theorem continued (data : Addresses g) {n : graph.Node} {r : scope.Occurrence} {e next}
    (get : g.nodes.val[n.val]? = some e) (entry : Container g r.owner r.container)
    (step : continues g p n r e.term = some next) {t : scope.Scopes}
    (seen : t.sites.val[n.val]? = some (some r)) : Sound g t next := by
  unfold continues at step
  split at step
  · rename_i i kind
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp step
    unfold below
    split
    · exact ⟨data.blocks _ (List.mem_of_getElem? get) _ kind,fun _ h => by cases h⟩
    refine ⟨data.blocks _ (List.mem_of_getElem? get) _ kind,?_⟩
    intro k eq
    cases eq
    exact ⟨r,seen,rfl,entry⟩
  cases Option.some.inj step
  exact entry

end RustM4.Access.Placement
