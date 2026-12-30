import Proofs.M4.DiscoverResponse
import Relations.M4.SourceImage

/-! Follow the returned discovery scan in the extracted kernel, using
the pinned Aeneas models of slices and vectors. A cursor retains the
reachability of the expression whose children it enumerates. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.discover Access.Root SourceImage.Discovery

namespace SourceLoadReachable

open Loading.ScanProof (Maintains row_frame member_frame)

private def Ready (g : graph.Graph) (root : graph.Instance) : Task → Prop
  | .Body b _ => Needed g root (.body b)
  | .Row n _ | .Children n _ _ => Needed g root (.row n)

private def Recorded (g : graph.Graph) (root : graph.Instance) (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, Needed g root (.row x.node) ∧ x.node.val < g.nodes.val.length

private def Traced (g : graph.Graph) (root : graph.Instance) (s : Scan) : Prop :=
  Recorded g root s.sites ∧ HoldsCells (Ready g root) s.work

variable {g : graph.Graph} {root : graph.Instance} {s t : Scan}
  {c : modules.discover.Context} {n : graph.Node}

private theorem enqueue {task work} (ok : Traced g root s) (here : Ready g root task)
    (push : walk.Pending.push s.work task = .ok work) : Traced g root {s with work := work} :=
  ⟨ok.1,ok.2.push here push⟩

private theorem rows {r : graph.Rows} (inside : r.val < g.rows.val.length)
    (need : ∀ j ∈ rowJobs g r, Needed g root j) (ok : Traced g root s)
    (run : Scan.rows s g r c = .ok t) : Traced g root t := by
  obtain ⟨v,get⟩ := Configured.Absent.element inside
  obtain ⟨xs,read,same⟩ := Ownership.source_rows (g := g) (id := r) (xs := v.val) ⟨v,get,rfl⟩
  rw [Scan.rows,read,bind_ok] at run
  refine row_frame (P := Traced g root) ?_ _ _ _ run ok
  intro m hit x w prior push
  refine enqueue (task := .Row m c) prior (need (.row m) ?_) push
  rw [same] at hit
  simp only [rowJobs,get,Option.map_some,Option.getD_some]
  exact List.mem_map.mpr ⟨m,hit,rfl⟩

/-- An inherited waiting handle can name an outer arm. Reachability
follows the actual arm read at this iteration in either case. -/
private theorem clauses (c : modules.discover.Context) {arms : alloc.vec.Vec graph.Arm}
    (need : ∀ arm ∈ arms.val, Needed g root (.body arm.body)) :
    ∀ x i, Maintains (Traced g root) x (Scan.clauses_loop x c arms i) := by
  apply Scan.clauses_loop.fixpoint_induct c arms
    (motive := fun loop => ∀ x i, Maintains (Traced g root) x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    rw [fetch,RustM2.deref_val,bind_ok] at run
    cases read : arms.val[j.val]? with
    | none =>
      rw [read] at run
      exact ih x j y run ok
    | some arm =>
      rw [read] at run
      obtain ⟨d,_,run⟩ := returned run
      obtain ⟨⟨a,branch⟩,pick,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      have same : arm = a := by
        split at pick <;> exact (Prod.mk.inj (Result.ok_injective pick)).1
      have here : Needed g root (.body a.body) := by
        rw [← same]
        exact need arm (List.mem_of_getElem? read)
      exact ih _ j y run (enqueue (task := .Body a.body {d with branch}) ok here push)
  cases Result.ok_injective run
  exact ok

private theorem body {b : graph.Instance} (edges : Ownership.Edges g)
    (ok : Traced g root s) (here : Needed g root (.body b))
    (run : Scan.body s g b c = .ok t) : Traced g root t := by
  unfold Scan.body at run
  obtain ⟨a,get,run⟩ := returned run
  have read := (Admit.body_iff ..).mp get
  obtain ⟨opens,output,_⟩ := edges.entries a (List.mem_of_getElem? read)
  have below : ∀ j ∈ contents g a, Needed g root j := fun _ h => .next (.body read) here h
  obtain ⟨family,decided,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have beforeOpens : Traced g root x := by
    cases family
    · have ordinary : contents g a = rowJobs g a.opens ++
          (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
        cases k : a.kind <;> simp [contents,k] at decided ⊢
      rw [ordinary] at below
      rw [ite_eq_right Bool.false_ne_true] at visit
      obtain ⟨_,_,visit⟩ := returned visit
      obtain ⟨_,outputs,properties⟩ := returned visit
      have seen := rows output (fun j h =>
        below j (List.mem_append_right _ (List.mem_append_right _ h))) ok outputs
      rw [Scan.properties,get,bind_ok] at properties
      refine member_frame (P := Traced g root) ?_ _ _ _ properties seen
      intro m p hit member d _ y w prior push
      refine enqueue (task := .Body p.body d) prior (below _ ?_) push
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨m,hit,by simp [propJob,member]⟩))
    have kind : a.kind = .Family := by cases k : a.kind <;> simp [k] at decided ⊢
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at visit
    refine clauses c ?_ _ _ _ visit ok
    intro arm hit
    apply below
    rw [contents,kind]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨arm,hit,rfl⟩)
  exact rows opens (fun j h => below j (List.mem_append_left _ h)) beforeOpens run

private theorem row (ok : Traced g root s) (here : Needed g root (.row n))
    (run : Scan.row s g n c = .ok t) : Traced g root t := by
  unfold Scan.row at run
  obtain ⟨e,get,run⟩ := returned run
  have read := (Admit.expr_iff ..).mp get
  obtain ⟨args,_,run⟩ := returned run
  cases args with
  | none =>
    have cursor : (do
        let p ← walk.Pending.push s.work (.Children n c 0#usize)
        .ok {s with work := p}) = .ok t → Traced g root t := by
      intro call
      obtain ⟨_,push,call⟩ := returned call
      cases Result.ok_injective call
      exact enqueue (task := .Children n c 0#usize) ok here push
    cases term : e.term <;> rw [term] at run
    case Block b =>
      obtain ⟨d,_,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      have item := Written.row read (es := []) (by rw [term]; rfl)
      rw [term] at item
      exact enqueue (task := .Body b d) ok (Needed.next item here List.mem_cons_self) push
    all_goals exact cursor run
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,ok.2⟩
    intro x mem
    change x ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.1 x old
    exact ⟨here,(List.getElem?_eq_some_iff.mp read).choose⟩

/-- The child cursor counts a dot fallback, but the scan never
puts that position on the stack as a row. -/
private theorem operand {e i m pos} (safe : Configured.Absent.Readable g)
    (here : Needed g root (.row n)) (read : g.nodes.val[n.val]? = some e)
    (get : walk.child g e.term i = .ok (some (m,pos))) (written : pos ≠ .Fallback) :
    Needed g root (.row m) := by
  obtain ⟨es,order,_⟩ := safe.terms e (List.mem_of_getElem? read)
  obtain ⟨_,call,atI⟩ := Ownership.child_order order i
  cases Result.ok_injective (call.symm.trans get)
  have entry := Written.row read order
  have shape : expression n es e.term = ⟨.row n,es.flatMap target,es.length + 2⟩ := by
    cases term : e.term
    case Block => rw [term,walk.child] at get; cases Result.ok_injective get
    all_goals rfl
  rw [shape] at entry
  have hit : Ownership.address (m,pos) ∈ es := List.mem_of_getElem? atI.symm
  refine .next entry here (List.mem_flatMap.mpr ⟨_,hit,?_⟩)
  cases pos <;> first | contradiction | exact List.mem_cons_self

private theorem visit {task : Task} (edges : Ownership.Edges g)
    (safe : Configured.Absent.Readable g) (ok : Traced g root s) (next : Ready g root task)
    (run : Scan.step s g task = .ok t) : Traced g root t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body edges ok next run
  | Row => exact row ok next run
  | Children n c i =>
    obtain ⟨e,read,run⟩ := returned run
    obtain ⟨child,get,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨m,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := enqueue (task := .Children n c j) ok next push
      obtain ⟨fallback,tag,run⟩ := returned run
      cases fallback
      · have written : pos ≠ .Fallback := fun eq => by rw [eq] at tag; cases Result.ok_injective tag
        rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨d,_,run⟩ := returned run
        obtain ⟨_,add,run⟩ := returned run
        cases Result.ok_injective run
        have hit := operand safe next ((Admit.expr_iff ..).mp read) get written
        exact enqueue (s := {s with work := p}) (task := .Row m d) more hit add
      rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact more

private theorem walkSites (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g) :
    ∀ x, Traced g root x → Returns (Recorded g root) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g root x → Returns (Recorded g root) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,pop,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.1
  | some task =>
    obtain ⟨y,step,run⟩ := returned run
    obtain ⟨inside,rest⟩ := ok.2.pop pop
    exact ih y (visit (s := {x with work := w}) edges safe ⟨ok.1,rest⟩ inside step) xs run

end SourceLoadReachable

open SourceLoadReachable

/-- Every returned site, including one in a waiting clause, has a path
from the scan root and a physical address in the graph being scanned. -/
theorem source_site_reachable {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, Needed g start.body (.row x.node) ∧ x.node.val < g.nodes.val.length := by
  unfold sites at scan
  obtain ⟨p,empty,scan⟩ := returned scan
  obtain ⟨_,push,scan⟩ := returned scan
  refine walkSites (root := start.body) edges safe _ ?_ xs scan
  refine ⟨by simp [Recorded,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Ready g start.body) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  exact Needed.start

end RustM4.SourceAdmission
