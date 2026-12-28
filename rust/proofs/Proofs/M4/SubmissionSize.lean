import Relations.M4.SubmissionRecord
import Relations.M4.ScanSpace

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

theorem positive (q : Request) : 0 < charge q := by
  cases q with
  | expression e _ => cases e <;> simp [charge]
  | _ => simp [charge]

structure Sizes (s : host.Submission) (n : Nat) : Prop where
  levels : s.arena.levels.val.length = 0
  words : s.arena.names.words.val.length ≤ n
  identity : s.arena.next_identity.val ≤ n
  nodes : s.arena.nodes.val.length ≤ n
  links : s.arena.links.val.length ≤ n
  rows : s.arena.rows.val.length ≤ n
  patterns : s.arena.patterns.val.length ≤ n
  bodies : s.arena.bodies.val.length ≤ n
  members : s.arena.members.val.length ≤ n
  access : s.access.val.length ≤ n
  parents : s.parents.val.length ≤ n
  opened : Registration.count s.parents.val ≤ n
  written : Admit.Walk.total s.arena ≤ n
  group : ∀ ps ∈ s.arena.patterns.val, ps.val.length ≤ n
  row : ∀ xs ∈ s.arena.rows.val, xs.val.length ≤ n
  comparisons : ∀ xs ∈ s.arena.links.val, xs.val.length ≤ n
  declarations : ∀ p ∈ s.parents.val, p.1.declarations.val.length ≤ n
  body : ∀ a ∈ s.arena.bodies.val, a.properties.val.length ≤ n ∧ a.arms.val.length ≤ n

variable {s t : host.Submission} {n : Nat} {id : Usize}

theorem Blank.sizes (b : Blank s) : Sizes s 1 := by
  constructor <;> simp [b.levels,b.names,b.identities,b.nodes,b.links,b.rows,b.patterns,b.declarations,
    b.members,b.access,b.parents,Registration.count,Admit.Walk.total]

theorem Sizes.compact (h : Sizes s n) (ok : 16 * n + 4 ≤ Usize.max) : Compact s := by
  rcases h with ⟨le,_,key,ns,_,rs,ps,bs,ms,acs,parents,op,decl,groups,rows,links,levels,bodies⟩
  have cells : Storage.cells s.arena ≤ 6 * n := by unfold Storage.cells;omega
  constructor
  · constructor <;> omega
  · constructor
    · omega
    · intro a ha
      obtain ⟨left,right⟩ := bodies a ha
      omega
    · intro p hp
      have := levels p hp
      omega
    intro c hc
    have := links c hc
    omega
  · constructor
    · constructor
      · intro p hp
        have := groups p hp
        unfold Small
        omega
      · intro r hr
        have := rows r hr
        unfold Small
        omega
      intro b hb
      have := (bodies b hb).1
      unfold Small
      omega
    intro p hp
    have := levels p hp
    unfold Small
    omega
  constructor <;> omega

theorem Formals.length {i xs ys} (h : Formals id i xs ys) : ys.length = xs.length := by
  induction h with
  | empty => rfl
  | next _ ih => simp [ih]

theorem Sizes.grow (h : Sizes s n) {k : Nat} (le : n ≤ k) : Sizes s k := by
  rcases h with ⟨same,w,key,ns,cs,rs,ps,bs,ms,acs,parents,op,decl,groups,rows,links,levels,bodies⟩
  exact ⟨same,w.trans le,key.trans le,ns.trans le,cs.trans le,rs.trans le,ps.trans le,bs.trans le,
    ms.trans le,acs.trans le,parents.trans le,op.trans le,decl.trans le,
    fun x m => (groups x m).trans le,fun x m => (rows x m).trans le,
    fun x m => (links x m).trans le,fun x m => (levels x m).trans le,
    fun x m => ⟨(bodies x m).1.trans le,(bodies x m).2.trans le⟩⟩

private theorem parent_size (h : Sizes s n) {l ns} {k : Nat} (r : Parent s t id l ns)
    (room : l.declarations.val.length + ns.length + 1 ≤ k) : Sizes t (n+k) := by
  obtain ⟨outer,_,_,add,graphEq,_,v,atV,exactAt⟩ := r
  have size : v.val.length = ns.length := by simp [exactAt.length]
  have bigger := h.grow (Nat.le_add_right n k)
  have old := h.patterns
  have openCount := h.opened
  have count : Registration.count t.parents.val = Registration.count s.parents.val +
      l.declarations.val.length := by simp [add,Registration.count]
  rw [outer,graphEq]
  constructor
  · exact h.levels
  · exact bigger.words
  · exact bigger.identity
  · exact bigger.nodes
  · exact bigger.links
  · exact bigger.rows
  · simp [atV];omega
  · exact bigger.bodies
  · exact bigger.members
  · exact bigger.access
  · have := h.parents
    simp [add];omega
  · exact (le_of_eq count).trans (by omega)
  · exact bigger.written
  · intro p hp
    simp [atV] at hp
    rcases hp with known|rfl
    · exact bigger.group _ known
    omega
  · exact bigger.row
  · exact bigger.comparisons
  · intro p hp
    simp [add] at hp
    rcases hp with known|rfl
    · exact bigger.declarations _ known
    dsimp
    omega
  exact bigger.body

private theorem expr_size (h : Sizes s n) {e loc}
    (r : Preserved s (.expression e loc) id t) :
    Sizes t (n+charge (.expression e loc)) := by
  obtain ⟨eq,_,links,nodes⟩ := r
  let k := charge (.expression e loc)
  have larger := h.grow (Nat.le_add_right n k)
  have pos : 0 < k := positive _
  have amount : t.arena.links.val.length ≤ n+k ∧
      ∀ xs ∈ t.arena.links.val, xs.val.length ≤ n+k := by
    have old := h.links
    unfold Links at links
    cases e
    case Compare x steps =>
      obtain ⟨v,atV,size⟩ := links
      have cost : k = steps.val.length + 1 := rfl
      constructor
      · simp [atV];omega
      intro xs hx
      simp [atV] at hx
      rcases hx with known|rfl
      · exact larger.comparisons _ known
      simp [size];omega
    all_goals
      simp only at links
      rw [links]
      exact ⟨larger.links,larger.comparisons⟩
  rw [eq]
  refine ⟨larger.levels,larger.words,larger.identity,?_,amount.1,larger.rows,larger.patterns,
    larger.bodies,larger.members,larger.access,larger.parents,larger.opened,larger.written,
    larger.group,larger.row,amount.2,larger.declarations,larger.body⟩
  have := h.nodes
  change t.arena.nodes.val.length ≤ n+k
  simp [nodes];omega

private theorem algorithm_size (h : Sizes s n) {a} (r : Algorithm s t id a) :
    Sizes t (n+charge (.algorithm a)) := by
  let k := charge (.algorithm a)
  have larger := h.grow (Nat.le_add_right n k)
  obtain ⟨outer,frame,fresh,_,⟨ids,arms,bodies,order,items⟩,members,access⟩ := r
  have decls : ids.val.length = a.scope.declarations.val.length := by
    simpa using congrArg List.length order
  have cost : k = ids.val.length + arms.val.length + 1 := by
    unfold k
    rw [decls,items]
    simp only [charge]
    cases a.body <;> simp [branches]
  have props : (payload a ids arms).properties = ids := by
    rcases a with ⟨_,_,body⟩
    cases body <;> rfl
  have arm : (payload a ids arms).arms = arms := by
    rcases a with ⟨_,_,body⟩
    cases body <;> rfl
  have old := h.written
  have total : Admit.Walk.total t.arena = Admit.Walk.total s.arena + ids.val.length := by
    simp [Admit.Walk.total,bodies,props]
  rw [outer,frame]
  refine ⟨larger.levels,larger.words,?_,larger.nodes,larger.links,larger.rows,larger.patterns,
    ?_,?_,?_,larger.parents,larger.opened,?_,larger.group,larger.row,larger.comparisons,
    larger.declarations,?_⟩
  · have := h.identity
    change t.arena.next_identity.val ≤ n+k
    omega
  · have := h.bodies
    change t.arena.bodies.val.length ≤ n+k
    simp [bodies];omega
  · have := h.members
    change t.arena.members.val.length ≤ n+k
    simp [members];omega
  · have := h.access
    change t.access.val.length ≤ n+k
    simp [access];omega
  · change Admit.Walk.total t.arena ≤ n+k
    omega
  intro b mem
  change b ∈ t.arena.bodies.val at mem
  simp [bodies] at mem
  rcases mem with known|rfl
  · exact larger.body _ known
  change _ ≤ n+k ∧ _ ≤ n+k
  rw [props,arm]
  constructor <;> omega

theorem Sizes.next (h : Sizes s n) {q : Request} (r : Preserved s q id t) :
    Sizes t (n+charge q) := by
  have bigger := h.grow (Nat.le_add_right n (charge q))
  have pos := positive q
  cases q with
  | word text =>
    obtain ⟨eq,_,_,_,size⟩ := r
    rw [eq]
    refine ⟨bigger.levels,?_,bigger.identity,bigger.nodes,bigger.links,bigger.rows,bigger.patterns,
      bigger.bodies,bigger.members,bigger.access,bigger.parents,bigger.opened,bigger.written,
      bigger.group,bigger.row,bigger.comparisons,bigger.declarations,bigger.body⟩
    exact size.trans (Nat.add_le_add h.words pos)
  | expression e span => exact expr_size h r
  | rows xs =>
    obtain ⟨eq,_,added⟩ := r
    rw [eq]
    refine ⟨bigger.levels,bigger.words,bigger.identity,bigger.nodes,bigger.links,?_,bigger.patterns,
      bigger.bodies,bigger.members,bigger.access,bigger.parents,bigger.opened,bigger.written,
      bigger.group,?_,bigger.comparisons,bigger.declarations,bigger.body⟩
    · have := h.rows
      simp [added,charge];omega
    intro ys mem
    simp [added] at mem
    rcases mem with known|rfl
    · exact bigger.row _ known
    simp [charge];omega
  | patterns xs =>
    obtain ⟨eq,frame,_,v,added,exactAt⟩ := r
    rw [eq,frame]
    refine ⟨bigger.levels,bigger.words,bigger.identity,bigger.nodes,bigger.links,bigger.rows,?_,
      bigger.bodies,bigger.members,bigger.access,bigger.parents,bigger.opened,bigger.written,
      ?_,bigger.row,bigger.comparisons,bigger.declarations,bigger.body⟩
    · have := h.patterns
      simp [added,charge];omega
    intro ps mem
    simp [added] at mem
    rcases mem with known|rfl
    · exact bigger.group _ known
    simp [exactAt.length,charge];omega
  | level l => exact parent_size h (l := l) (ns := []) r (by simp [charge])
  | named l ns => exact parent_size h (l := l) (ns := ns.val) r (by simp [charge])
  | builtin b =>
    obtain ⟨eq,fresh,_,added⟩ := r
    rw [eq]
    refine ⟨bigger.levels,bigger.words,?_,bigger.nodes,bigger.links,bigger.rows,bigger.patterns,
      ?_,bigger.members,bigger.access,bigger.parents,bigger.opened,?_,bigger.group,bigger.row,
      bigger.comparisons,bigger.declarations,?_⟩
    · exact (le_of_eq fresh).trans (Nat.add_le_add h.identity pos)
    · have := h.bodies
      simp [added,charge];omega
    · simpa [Admit.Walk.total,added,native] using bigger.written
    intro x mem
    simp [added] at mem
    rcases mem with known|rfl
    · exact bigger.body _ known
    simp [native]
  | algorithm a => exact algorithm_size h r

theorem Record.bounded {qs ids} (r : Record qs ids s) : Sizes s (size qs) := by
  induction r with
  | initial start => exact start.sizes
  | @next qs ids s q id t _ kept ih =>
    simpa [size,Nat.add_assoc] using ih.next kept

end RustM4.Host.Input
