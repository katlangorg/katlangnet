import Proofs.M4.SourceChoosingEdges

/-! The walk that groups the equations of a domain ends. It meets a vertex
once. Every step uses up an edge, a waiting step or a new vertex. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

abbrev Vertex := signature.components.Vertex
abbrev Dfs := signature.components.Dfs

/-- A sum over items and their places. -/
def tally {α : Type} (f : Nat → α → Nat) : Nat → List α → Nat
  | _, [] => 0
  | i, x::xs => f i x + tally f (i+1) xs

theorem tally_set {α : Type} (f : Nat → α → Nat) {x d : α} : ∀ (xs : List α) (b k : Nat), xs[k]? = some x →
    tally f b (xs.set k d) + f (b+k) x = tally f b xs + f (b+k) d
  | [], b, k, h => by simp at h
  | a::xs, b, .zero, h => by simp at h; subst h; simp [tally]; omega
  | a::xs, b, .succ k, h => by
    have := tally_set (d := d) f xs (b+1) k (by simpa using h)
    rw [show b + 1 + k = b + (k+1) by omega] at this
    change f b a + tally f (b+1) (xs.set k d) + f (b+(k+1)) x = f b a + tally f (b+1) xs + f (b+(k+1)) d
    omega

theorem kept_by_set {α : Type} {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) : xs.set i a = xs := by
  obtain ⟨less,eq⟩ := List.getElem?_eq_some_iff.mp h
  subst eq
  exact List.set_getElem_self less

/-- When each vertex was met. -/
def marks (v : alloc.vec.Vec Vertex) : List (Option Usize) := v.val.map (·.index)

/-- The number of vertices that were met. -/
def entered (is : List (Option Usize)) : Nat := (is.map fun i => if i.isSome then 1 else 0).sum

theorem entered_le : ∀ is : List (Option Usize), entered is ≤ is.length
  | [] => by simp [entered]
  | i::is => by
    have := entered_le is
    unfold entered at this ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

/-- The number of edges of a vertex. -/
def out (e : signature.components.Edges) (v : Nat) : Nat :=
  ((e.adj.val[v]?).map fun r => r.val.length).getD 0

/-- The steps that the vertices cause that are not met yet. -/
def owed (e : signature.components.Edges) (is : List (Option Usize)) : Nat :=
  tally (fun v i => if i.isSome then 0 else 2 * out e v + 4) 0 is

/-- The steps that a waiting step causes before it is used up. -/
def cost (e : signature.components.Edges) : signature.components.Step → Nat
  | .Scan v i => 2 * (out e v.val - i.val) + 1
  | .Resume _ _ => 1

def scans : signature.components.Step → Nat
  | .Scan _ _ => 1
  | .Resume _ _ => 0

def Within (n : Nat) : signature.components.Step → Prop
  | .Scan v _ => v.val < n
  | .Resume v c => v.val < n ∧ c.val < n

def Grouped (v : alloc.vec.Vec Vertex) (G : Nat) : Prop := ∀ u ∈ v.val, ∀ g, u.group = some g → g.val < G

/-- The walk between two steps. `c` and `w` stand for a step that was just
taken from the stack: whether it was a scan, and that it was there. -/
structure Dive (n : Nat) (s : Dfs) (ps : List Usize) (ws : List signature.components.Step) (c w : Nat) :
    Prop where
  size : s.vertices.val.length = n
  path : RustM4.Stack s.path ps
  work : RustM4.Stack s.work ws
  within : ∀ x ∈ ws, Within n x
  deep : ps.length ≤ entered (marks s.vertices)
  wide : ws.length + w ≤ 2 * entered (marks s.vertices)
  count : s.groups.val + (ws.map scans).sum + c ≤ entered (marks s.vertices)
  grouped : Grouped s.vertices s.groups.val

/-- What the walk still costs. -/
def due (e : signature.components.Edges) (s : Dfs) (ws : List signature.components.Step) : Nat :=
  owed e (marks s.vertices) + (ws.map (cost e)).sum

variable {n T : Nat} {e : signature.components.Edges} {s : Dfs} {ps : List Usize}
  {ws : List signature.components.Step}

theorem Dive.weaken {c w c' w' : Nat} (d : Dive n s ps ws c w) (h : c' ≤ c) (h' : w' ≤ w) : Dive n s ps ws c' w' :=
  ⟨d.size,d.path,d.work,d.within,d.deep,by have := d.wide; omega,by have := d.count; omega,d.grouped⟩

theorem vertex_runs (size : s.vertices.val.length = n) {i : Usize} (low : i.val < n) :
    signature.components.Dfs.at s i ⦃ v => s.vertices.val[i.val]? = some v ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, s.vertices.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (size ▸ low)⟩
  exact returns (x := x) (by simp [signature.components.Dfs.at,fetch,deref_val,read]) read

theorem target_runs (h : Adj n e T) (v i : Usize) :
    signature.components.Edges.next e v i ⦃ o => ∀ x, o = some x → x.val < n ∧ i.val < out e v.val ⦄ := by
  unfold signature.components.Edges.next
  simp only [deref_val,fetch,bind_ok]
  cases row : e.adj.val[v.val]? with
  | none => exact returns rfl (by simp)
  | some r =>
    dsimp only
    cases read : r.val[i.val]? with
    | none => exact returns rfl (by simp)
    | some x =>
      refine returns rfl ?_
      rintro _ ⟨⟩
      refine ⟨h.ends r (List.mem_of_getElem? row) x (List.mem_of_getElem? read),?_⟩
      simp only [out,row,Option.map_some,Option.getD_some]
      exact (List.getElem?_eq_some_iff.mp read).1

theorem relax_runs {G : Nat} (grouped : Grouped s.vertices G) (i low : Usize) :
    signature.components.Dfs.relax s i low ⦃ z => ∃ v, z = {s with vertices := v} ∧
      marks v = marks s.vertices ∧ Grouped v G ⦄ := by
  unfold signature.components.Dfs.relax
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  cases read : s.vertices.val[i.val]? with
  | none =>
    refine returns rfl ⟨s.vertices,?_,rfl,grouped⟩
    rw [show (⟨s.vertices.slice.set_opt i none⟩ : alloc.vec.Vec _) = s.vertices from RustM3.Slots.untouched _ _]
  | some x =>
    have mem := List.mem_of_getElem? read
    have writes : ∀ d : Vertex, d.index = x.index → d.group = x.group →
        marks (RustM3.write s.vertices i d) = marks s.vertices ∧ Grouped (RustM3.write s.vertices i d) G := by
      intro d index group
      constructor
      · unfold marks
        rw [RustM3.write_val,List.map_set,index]
        exact kept_by_set (by simp [read])
      · intro u hu g eq
        rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hu) with old | rfl
        · exact grouped u old g eq
        · exact grouped x mem g (group ▸ eq)
    dsimp only
    split
    · exact returns rfl ⟨RustM3.write s.vertices i {x with low := low},rfl,writes _ rfl rfl⟩
    · exact returns rfl ⟨RustM3.write s.vertices i x,rfl,writes _ rfl rfl⟩

/-- Leaving a group gives its vertices the same number. -/
theorem finish_loop_runs (node : Usize) : ∀ (ps : List Usize) (s : Dfs), RustM4.Stack s.path ps →
    ∀ G, Grouped s.vertices G → s.groups.val < G →
    signature.components.Dfs.finish_loop s node ⦃ v p w _i k => marks v = marks s.vertices ∧
      (∃ ps', RustM4.Stack p ps' ∧ ps'.length ≤ ps.length) ∧ w = s.work ∧ k = s.groups ∧ Grouped v G ⦄ := by
  intro ps
  induction ps with
  | nil =>
    intro s path G grouped more
    rw [signature.components.Dfs.finish_loop.eq_def,RustM4.Stack.nil path,bind_ok]
    exact returns rfl ⟨rfl,⟨[],path,le_rfl⟩,rfl,rfl,grouped⟩
  | cons j ps ih =>
    intro s path G grouped more
    obtain ⟨p,pop,rest⟩ := RustM4.Stack.pop path
    have onward : ∀ v : alloc.vec.Vec Vertex, marks v = marks s.vertices → Grouped v G →
        (if node = j then Result.ok (v,p,s.work,s.next,s.groups)
          else signature.components.Dfs.finish_loop {s with vertices := v, path := p} node)
        ⦃ v p w _i k => marks v = marks s.vertices ∧ (∃ ps', RustM4.Stack p ps' ∧ ps'.length ≤ (j::ps).length) ∧
          w = s.work ∧ k = s.groups ∧ Grouped v G ⦄ := by
      intro v same grouped'
      split
      · exact returns rfl ⟨same,⟨ps,rest,by simp⟩,rfl,rfl,grouped'⟩
      · refine WP.spec_mono (ih {s with vertices := v, path := p} rest G grouped' more) ?_
        rintro ⟨v',p',w',i',k'⟩ ⟨same',⟨ps',rest',less⟩,work,groups,grouped2⟩
        exact ⟨same'.trans same,⟨ps',rest',by simp only [List.length_cons]; omega⟩,work,groups,grouped2⟩
    rw [signature.components.Dfs.finish_loop.eq_def,pop,bind_ok]
    simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
    cases read : s.vertices.val[j.val]? with
    | none =>
      dsimp only
      rw [show (⟨s.vertices.slice.set_opt j none⟩ : alloc.vec.Vec _) = s.vertices from RustM3.Slots.untouched _ _,
        bind_ok]
      exact onward s.vertices rfl grouped
    | some x =>
      dsimp only
      rw [bind_ok]
      refine onward (RustM3.write s.vertices j {x with group := some s.groups}) ?_ ?_
      · unfold marks
        rw [RustM3.write_val,List.map_set]
        exact kept_by_set (by simp [read])
      · intro u hu g eq
        rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hu) with old | rfl
        · exact grouped u old g eq
        · cases eq; exact more

theorem enter_vertex_runs {G : Nat} (size : s.vertices.val.length = n) (path : RustM4.Stack s.path ps)
    (work : RustM4.Stack s.work ws) (grouped : Grouped s.vertices G) {i : Usize} (low : i.val < n)
    (deep : ps.length < Usize.max) (wide : ws.length < Usize.max) :
    signature.components.Dfs.enter s i ⦃ z => RustM4.Stack z.path (i::ps) ∧
      RustM4.Stack z.work (.Scan i 0#usize::ws) ∧ z.groups = s.groups ∧ Grouped z.vertices G ∧
      ∃ t, marks z.vertices = (marks s.vertices).set i.val (some t) ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, s.vertices.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem (size ▸ low)⟩
  unfold signature.components.Dfs.enter
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,held,read,uncurry_apply_pair]
  obtain ⟨p,push,pile⟩ := path.push i deep
  obtain ⟨p1,push1,pile1⟩ := work.push (.Scan i 0#usize) wide
  simp only [push,push1,bind_ok]
  refine returns rfl ⟨pile,pile1,rfl,?_,s.next,?_⟩
  · intro u hu g eq
    rcases List.mem_or_eq_of_mem_set (l := s.vertices.val) (by
      exact (RustM3.write_val s.vertices i {x with index := some s.next, low := s.next}) ▸ hu) with old | rfl
    · exact grouped u old g eq
    · exact grouped x (List.mem_of_getElem? read) g eq
  · change marks (RustM3.write s.vertices i {x with index := some s.next, low := s.next}) = _
    unfold marks
    rw [RustM3.write_val,List.map_set]

/-- A vertex that is met moves from the open ones to the met ones. -/
theorem met_once {is : List (Option Usize)} {i : Nat} (fresh : is[i]? = some none) (t : Usize) :
    entered (is.set i (some t)) = entered is + 1 ∧
      owed e (is.set i (some t)) + (2 * out e i + 4) = owed e is := by
  have first := replaced (fun i : Option Usize => if i.isSome then 1 else 0) is i fresh (d := some t)
  have second := tally_set (fun v (i : Option Usize) => if i.isSome then 0 else 2 * out e v + 4) is 0 i fresh
    (d := some t)
  simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,
    Nat.zero_add] at first second
  exact ⟨first,second⟩

/-- One scan step makes the remaining walk shorter. -/
theorem scan_runs (h : Adj n e T) (small : 2 * n ≤ Usize.max) (d : Dive n s ps ws 1 1) {node i : Usize}
    (low : node.val < n) :
    signature.components.Dfs.scan s e node i ⦃ z => ∃ ps' ws', Dive n z ps' ws' 0 0 ∧
      due e z ws' < due e s ws + cost e (.Scan node i) ⦄ := by
  have met := entered_le (marks s.vertices)
  have length : (marks s.vertices).length = n := by simpa [marks] using d.size
  have count := d.count
  have wide := d.wide
  have deep := d.deep
  unfold signature.components.Dfs.scan
  step with target_runs h node i as ⟨o,ends⟩
  cases o with
  | none =>
    dsimp only
    step with vertex_runs d.size low as ⟨v,read⟩
    have stop : s.groups.val + 1 ≤ Usize.max := by omega
    have leaves : signature.components.Dfs.finish s node ⦃ z => ∃ ps' ws', Dive n z ps' ws' 0 0 ∧
        due e z ws' < due e s ws + cost e (.Scan node i) ⦄ := by
      unfold signature.components.Dfs.finish
      have next : (core.num.Usize.saturating_add s.groups 1#usize).val = s.groups.val + 1 :=
        RustM3.add_val _ _ (by simpa using stop)
      step with finish_loop_runs node ps s d.path (s.groups.val+1)
        (fun u hu g eq => Nat.lt_succ_of_lt (d.grouped u hu g eq)) (by omega)
        as ⟨v,p,w,i1,k,same,ps',path,less,work,groups,grouped⟩
      subst work groups
      simp only [lift,bind_ok]
      have sizes : v.val.length = n := by
        have := congrArg List.length same
        simp only [marks,List.length_map] at this
        exact this.trans d.size
      refine returns rfl ⟨ps',ws,⟨sizes,path,d.work,d.within,?_,?_,?_,?_⟩,?_⟩
      · dsimp only; rw [same]; omega
      · dsimp only; rw [same]; omega
      · dsimp only; rw [same,next]; omega
      · dsimp only; rw [next]; exact grouped
      · unfold due; dsimp only; rw [same]; simp only [cost]; omega
    have stays : (Result.ok s) ⦃ z => ∃ ps' ws', Dive n z ps' ws' 0 0 ∧
        due e z ws' < due e s ws + cost e (.Scan node i) ⦄ :=
      returns rfl ⟨ps,ws,d.weaken (by omega) (by omega),by simp only [cost]; omega⟩
    cases v.index with
    | none =>
      simp only [bind_ok,Bool.false_eq_true,ite_false]
      exact stays
    | some start =>
      dsimp only
      by_cases top : start = v.low
      · simp only [top,ite_true,bind_ok]; exact leaves
      · simp only [top,ite_false,bind_ok,Bool.false_eq_true]; exact stays
  | some x =>
    obtain ⟨inside,within⟩ := ends x rfl
    have edge : out e node.val ≤ Usize.max := by
      unfold out
      cases row : e.adj.val[node.val]? with
      | none => simp
      | some r => simp
    have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 :=
      RustM3.add_val _ _ (by simp; omega)
    simp only [lift,bind_ok]
    obtain ⟨p,push,pile⟩ := d.work.push (.Scan node (core.num.Usize.saturating_add i 1#usize)) (by omega)
    rw [push,bind_ok]
    step with vertex_runs (s := {s with work := p}) (n := n) d.size inside as ⟨v,read⟩
    have onward : Dive n {s with work := p} ps
        (.Scan node (core.num.Usize.saturating_add i 1#usize)::ws) 0 0 := by
      refine ⟨d.size,d.path,pile,?_,deep,by simp only [List.length_cons]; omega,?_,d.grouped⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | old
        · exact low
        · exact d.within w old
      · simp only [List.map_cons,List.sum_cons,scans]; omega
    have paid : ∀ v : alloc.vec.Vec Vertex, marks v = marks s.vertices →
        owed e (marks v) + ((signature.components.Step.Scan node (core.num.Usize.saturating_add i 1#usize)::ws).map
          (cost e)).sum < due e s ws + cost e (.Scan node i) := by
      intro v same
      unfold due
      rw [same]
      simp only [List.map_cons,List.sum_cons,cost,next]
      omega
    cases seen : v.index with
    | none =>
      dsimp only
      have fresh : (marks s.vertices)[x.val]? = some none := by simp [marks,read,seen]
      have grown : ∀ t, _ := fun t => met_once (e := e) fresh t
      have full := entered_le ((marks s.vertices).set x.val (some 0#usize))
      rw [(grown 0#usize).1,List.length_set,length] at full
      obtain ⟨p1,push1,pile1⟩ := pile.push (.Resume node x) (by simp only [List.length_cons]; omega)
      simp only [push1,bind_ok]
      refine WP.spec_mono (enter_vertex_runs (s := {s with work := p1}) d.size d.path pile1 d.grouped inside
        (by omega) (by simp only [List.length_cons]; omega)) ?_
      rintro z ⟨path,work,groups,grouped,t,same⟩
      dsimp only at same groups grouped
      obtain ⟨one,two⟩ := grown t
      refine ⟨_,_,⟨?_,path,work,?_,?_,?_,?_,?_⟩,?_⟩
      · have := congrArg List.length same
        simpa [marks,length] using this.trans (by simp [length])
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | rfl | old
        · exact inside
        · exact ⟨low,inside⟩
        · exact low
        · exact d.within w old
      · rw [same,one]; simp only [List.length_cons]; omega
      · rw [same,one]; simp only [List.length_cons]; omega
      · rw [same,one,groups]; simp only [List.map_cons,List.sum_cons,scans]; omega
      · rw [groups]; exact grouped
      · unfold due
        rw [same]
        simp only [List.map_cons,List.sum_cons,cost,next]
        have zero : (0#usize : Usize).val = 0 := rfl
        rw [zero]
        omega
    | some first =>
      dsimp only
      cases group : v.group with
      | none =>
        change signature.components.Dfs.relax {s with work := p} node first ⦃ _ ⦄
        refine WP.spec_mono (relax_runs (s := {s with work := p}) d.grouped node first) ?_
        rintro z ⟨v',rfl,same,grouped⟩
        dsimp only at same
        refine ⟨ps,_,⟨?_,onward.path,onward.work,onward.within,?_,?_,?_,grouped⟩,paid v' same⟩
        · have := congrArg List.length same
          simpa [marks,d.size] using this
        · dsimp only; rw [same]; exact onward.deep
        · dsimp only; rw [same]; exact onward.wide
        · dsimp only; rw [same]; exact onward.count
      | some g => exact returns rfl ⟨ps,_,onward,paid s.vertices rfl⟩

theorem visit_loop_runs (h : Adj n e T) (small : 2 * n ≤ Usize.max) : ∀ (N : Nat) (s : Dfs) (ps : List Usize)
    (ws : List signature.components.Step), due e s ws = N → Dive n s ps ws 0 0 →
      signature.components.Dfs.visit_loop s e
        ⦃ v p w i k => ∃ ps', Dive n ⟨v,p,w,i,k⟩ ps' [] 0 0 ⦄ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro s ps ws size d
    rw [signature.components.Dfs.visit_loop.eq_def]
    cases ws with
    | nil =>
      rw [RustM4.Stack.nil d.work,bind_ok]
      exact returns rfl ⟨ps,d⟩
    | cons x ws =>
      obtain ⟨p,pop,rest⟩ := RustM4.Stack.pop d.work
      rw [pop,bind_ok]
      have within := d.within x (by simp)
      have wide := d.wide
      have count := d.count
      simp only [List.length_cons,List.map_cons,List.sum_cons] at wide count
      cases x with
      | Scan node i =>
        have left : Dive n {s with work := p} ps ws 1 1 :=
          ⟨d.size,d.path,rest,fun w hw => d.within w (by simp [hw]),d.deep,by omega,
            by simp only [scans] at count; dsimp only; omega,d.grouped⟩
        step with scan_runs h small left (node := node) (i := i) within as ⟨z,ps',ws',ok,less⟩
        refine ih _ ?_ z ps' ws' rfl ok
        rw [←size]
        refine lt_of_lt_of_eq less ?_
        simp only [due,List.map_cons,List.sum_cons]
        omega
      | Resume node child =>
        step with vertex_runs (s := {s with work := p}) (n := n) d.size within.2 as ⟨v,_⟩
        step with relax_runs (s := {s with work := p}) d.grouped node v.low as ⟨z,v',eq,same,grouped⟩
        subst eq
        have sizes : v'.val.length = n := by
          have := congrArg List.length same
          simpa [marks,d.size] using this
        refine ih _ ?_ _ ps ws rfl ⟨sizes,d.path,rest,fun w hw => d.within w (by simp [hw]),?_,?_,?_,grouped⟩
        · rw [←size]
          simp only [due,List.map_cons,List.sum_cons,cost,same]
          omega
        · dsimp only; rw [same]; exact d.deep
        · dsimp only; rw [same]; omega
        · dsimp only; rw [same]; simp only [scans] at count; omega

theorem visit_vertex_runs (h : Adj n e T) (small : 2 * n ≤ Usize.max) (d : Dive n s ps [] 0 0) {root : Usize}
    (low : root.val < n) (fresh : (marks s.vertices)[root.val]? = some none) :
    signature.components.Dfs.visit s root e ⦃ z => ∃ ps', Dive n z ps' [] 0 0 ⦄ := by
  have length : (marks s.vertices).length = n := by simpa [marks] using d.size
  have full := entered_le ((marks s.vertices).set root.val (some 0#usize))
  rw [(met_once (e := e) fresh 0#usize).1,List.length_set,length] at full
  have deep := d.deep
  have wide := d.wide
  have count := d.count
  unfold signature.components.Dfs.visit
  step with enter_vertex_runs d.size d.path d.work d.grouped low (by omega) (by simp; omega)
    as ⟨z,path,work,groups,grouped,t,same⟩
  have one := (met_once (e := e) fresh t).1
  have ok : Dive n z (root::ps) [.Scan root 0#usize] 0 0 := by
    refine ⟨?_,path,work,?_,?_,?_,?_,by rw [groups]; exact grouped⟩
    · have := congrArg List.length same
      simpa [marks,length] using this.trans (by simp [length])
    · intro w hw
      simp only [List.mem_singleton] at hw
      exact hw ▸ low
    · rw [same,one]; simp only [List.length_cons]; omega
    · rw [same,one]; simp only [List.length_cons,List.length_nil]; omega
    · rw [same,one,groups]; simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,scans] at *; omega
  refine WP.spec_bind (visit_loop_runs h small _ z _ _ rfl ok) ?_
  rintro ⟨v,p,w,i,k⟩ ⟨ps',done⟩
  exact returns rfl ⟨ps',done⟩

end RustM4.Configured.SourceChoosing
