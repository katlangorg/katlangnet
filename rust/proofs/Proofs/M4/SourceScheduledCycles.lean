import Proofs.M4.Stack

/-! One cycle check of the structure solver returns for every path mode.
A walk paints a fresh seat before it pushes the handle, so the handles on
the path and the fresh seats keep one sum. It starts at no more than the
number of marks, whatever earlier walks painted, and leaves room for each
push. Shared successors, repeated handles and loops need no premise. The
last handle may lack a seat or a successor. Facts change only while the
path to a closed loop is emptied. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel RustM2
open katlang_kernel.«structure» katlang_kernel.«structure».solve

namespace SourceScheduledCycles

variable {g : graph.Graph} {s : scope.Scopes} {mode : Path} {i : graph.Instance}
  {V : graph.Instance → Prop} {P : Facts → Prop} {Q : Queue → Prop}
  {ms ns : Slice Colour} {k : Usize}

/-- The local reads and writes of a check. No field mentions a mark, a
path or a loop. -/
private structure Local (g : graph.Graph) (s : scope.Scopes) (mode : Path)
    (V : graph.Instance → Prop) (P : Facts → Prop) (Q : Queue → Prop) : Prop where
  level : ∀ i, V i → i.val < s.levels.val.length
  slot : ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) → k.val < s.order.val.length
  read : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
    i.val < f.summaries.val.length
  step : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
    ∃ n, successor f g i mode = .ok n ∧ ∀ x, n = some x → V x.body
  write : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
    ∀ a back, Facts.edit f i = .ok (a,back) →
      P (back {a with endpoint := .Refused}) ∧ P (back {a with surface := .Known i}) ∧
      P (back {a with direct := .Known i}) ∧ P (back {a with extent := .Endless}) ∧
      P (back {a with returned := true})
  notify : ∀ q, Q q → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
    ∃ u, Queue.changed q s i = .ok u ∧ Q u

/-- Every handle on the path has a seat in this operation. -/
private def Seated (s : scope.Scopes) (V : graph.Instance → Prop) (i : graph.Instance) : Prop :=
  V i ∧ ∃ k, scope.Scopes.place s i = .ok (some k)

/-- The seats that no walk has painted. -/
private def fresh (ms : Slice Colour) : Nat :=
  ms.val.countP fun | .Fresh => true | _ => false

private theorem placed (valid : i.val < s.levels.val.length) :
    ∃ o, scope.Scopes.place s i = .ok o := by
  unfold scope.Scopes.place
  simp only [scope.Scopes.level,fetch,deref_val,List.getElem?_eq_getElem valid,bind_ok,lift]
  split <;> exact ⟨_,rfl⟩

private theorem painted (seat : scope.Scopes.place s i = .ok (some k))
    (low : k.val < ms.val.length) (c : Colour) :
    ∃ ns, paint ms s i c = .ok ns ∧ ns.val = ms.val.set k.val c := by
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Colour) ms k =
      .ok (ms.val[k.val]?,ms.set_opt k) := by rfl
  unfold paint
  simp only [seat,bind_ok,edit,uncurry_apply_pair,List.getElem?_eq_getElem low]
  exact ⟨_,rfl,RustM3.write_val ⟨ms⟩ k c⟩

/-- A handle without a seat reads as done. -/
private theorem coloured {o : Option Usize} (seat : scope.Scopes.place s i = .ok o)
    (slot : ∀ k, o = some k → k.val < ms.val.length) :
    ∃ c, colour ms s i = .ok c ∧
      (c = .Fresh → ∃ k, o = some k ∧ ms.val[k.val]? = some .Fresh) := by
  unfold colour
  rw [seat,bind_ok]
  cases o with
  | none => exact ⟨.Done,rfl,nofun⟩
  | some k =>
    have get := List.getElem?_eq_getElem (slot k rfl)
    simp only [fetch,get,bind_ok]
    exact ⟨_,rfl,fun same => ⟨k,rfl,get.trans (congrArg some same)⟩⟩

private theorem spent (read : ms.val[k.val]? = some .Fresh)
    (eq : ns.val = ms.val.set k.val .Visiting) : fresh ns + 1 = fresh ms := by
  obtain ⟨low,same⟩ := List.getElem?_eq_some_iff.mp read
  have found : 0 < fresh ms :=
    List.countP_pos_iff.mpr ⟨_,List.getElem_mem low,by simp only [same]⟩
  unfold fresh at found ⊢
  rw [eq,List.countP_set low,same]
  simp only [ite_true,Bool.false_eq_true,ite_false]
  omega

private theorem edited {f : Facts} (valid : i.val < f.summaries.val.length) :
    ∃ a back, Facts.edit f i = .ok (a,back) := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  unfold Facts.edit
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,
    List.getElem?_eq_getElem valid]
  exact ⟨_,_,rfl⟩

/-- Follow successors while the seat is fresh. The push has room because
the seat just painted no longer counts. -/
private theorem walked (ok : Local g s mode V P Q) {f : Facts} (facts : P f) (n : Nat) :
    ∀ {ms : Slice Colour} {p : walk.Pending (graph.Instance × Bool)} {xs i}, fresh ms = n →
      ms.val.length = s.order.val.length → Stack p xs → (∀ e ∈ xs, Seated s V e.1) →
      xs.length + n ≤ Usize.max → V i →
      ∃ ns r ys j, visit_loop0 g s f ms mode p i = .ok (ns,r,j) ∧
        ns.val.length = s.order.val.length ∧ Stack r ys ∧ (∀ e ∈ ys, Seated s V e.1) ∧ V j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ms p xs i count size stack held room valid
    obtain ⟨o,seat⟩ := placed (ok.level i valid)
    obtain ⟨c,look,new⟩ := coloured (ms := ms) seat
      (fun k eq => size ▸ ok.slot i valid k (eq ▸ seat))
    rw [visit_loop0,look,bind_ok]
    cases c with
    | Visiting | Done =>
      simp only [bind_ok,Bool.false_eq_true,ite_false]
      exact ⟨ms,p,xs,i,rfl,size,stack,held,valid⟩
    | Fresh =>
      obtain ⟨k,rfl,read⟩ := new rfl
      obtain ⟨o,next,reach⟩ := ok.step f facts i valid k seat
      simp only [bind_ok,ite_true,next]
      cases o with
      | none => exact ⟨ms,p,xs,i,rfl,size,stack,held,valid⟩
      | some x =>
        obtain ⟨ns,mark,eq⟩ := painted seat (size ▸ ok.slot i valid k seat) .Visiting
        have less := spent read eq
        obtain ⟨r,push,more⟩ := stack.push (i,x.pending) (by omega)
        simp only [mark,push,bind_ok]
        refine ih (n - 1) (by omega) (by omega) (by rw [eq,List.length_set,size]) more
          (fun e mem => ?_) (by simp only [List.length_cons]; omega) (reach x rfl)
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨valid,k,seat⟩
        · exact held e mem

/-- Empty the path. Past a closed loop each popped handle takes its edits
and wakes its readers. A direct receiver without a member does neither. -/
private theorem unwound (ok : Local g s mode V P Q) (repeated : Bool)
    {xs : List (graph.Instance × Bool)} :
    ∀ {p : walk.Pending (graph.Instance × Bool)} {f q} {ms : Slice Colour}, Stack p xs →
      (∀ e ∈ xs, Seated s V e.1) → ms.val.length = s.order.val.length → P f → Q q →
      ∃ h u ns, visit_loop1 p s f q ms mode repeated = .ok (h,u,ns) ∧ P h ∧ Q u ∧
        ns.val.length = s.order.val.length := by
  induction xs with
  | nil =>
    intro p f q ms stack _ size facts queue
    rw [visit_loop1,stack.nil,bind_ok]
    exact ⟨f,q,ms,rfl,facts,queue,size⟩
  | cons e xs ih =>
    intro p f q ms stack held size facts queue
    obtain ⟨i,member⟩ := e
    obtain ⟨valid,k,seat⟩ := held _ List.mem_cons_self
    have later := fun e mem => held e (List.mem_cons_of_mem _ mem)
    obtain ⟨r,pop,rest⟩ := stack.pop
    obtain ⟨ns,mark,eq⟩ := painted seat (size ▸ ok.slot i valid k seat) .Done
    have same : ns.val.length = s.order.val.length := by rw [eq,List.length_set,size]
    rw [visit_loop1,pop,bind_ok]
    simp only [uncurry_apply_pair,mark,bind_ok]
    cases repeated with
    | false => exact ih rest later same facts queue
    | true =>
      obtain ⟨a,back,edit⟩ := edited (ok.read f facts i valid k seat)
      obtain ⟨u,wake,kept⟩ := ok.notify q queue i valid k seat
      obtain ⟨refused,surface,direct,endless,_⟩ := ok.write f facts i valid k seat a back edit
      simp only [ite_true]
      cases mode with
      | Target | Surface | Direct =>
        simp only [edit,wake,bind_ok,uncurry_apply_pair]
        exact ih rest later same (by assumption) kept
      | Receiver =>
        cases member with
        | false =>
          simp only [edit,wake,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false]
          exact ih rest later same endless kept
        | true =>
          obtain ⟨b,again,flag⟩ := edited (ok.read _ endless i valid k seat)
          obtain ⟨_,_,_,_,returned⟩ := ok.write _ endless i valid k seat b again flag
          simp only [edit,wake,flag,bind_ok,uncurry_apply_pair,ite_true]
          exact ih rest later same returned kept
      | DirectReceiver =>
        cases member with
        | false => exact ih rest later same facts queue
        | true =>
          simp only [edit,wake,bind_ok,uncurry_apply_pair,ite_true]
          exact ih rest later same direct kept

/-- One walk. The path starts empty, so its room is the fresh seats. -/
private theorem visited (ok : Local g s mode V P Q) {f q} (facts : P f) (queue : Q q)
    (size : ms.val.length = s.order.val.length) (valid : V i) :
    ∃ h u ns, visit g s f q ms i mode = .ok (h,u,ns) ∧ P h ∧ Q u ∧
      ns.val.length = s.order.val.length := by
  obtain ⟨p,start,empty⟩ := Stack.fresh (graph.Instance × Bool)
  have room : fresh ms ≤ ms.val.length := List.countP_le_length
  have full := ms.property
  obtain ⟨ns,r,ys,j,walk,length,stack,held,last⟩ :=
    walked ok facts (fresh ms) rfl size empty (by simp) (by simp; omega) valid
  obtain ⟨o,seat⟩ := placed (ok.level j last)
  obtain ⟨c,look,_⟩ := coloured (ms := ns) seat
    (fun k eq => length ▸ ok.slot j last k (eq ▸ seat))
  unfold visit
  rw [start,bind_ok,walk,bind_ok]
  simp only [uncurry_apply_pair]
  rw [look,bind_ok]
  cases c <;> simp only [bind_ok] <;> exact unwound ok _ stack held length facts queue

private theorem blank {xs : List graph.Instance} :
    ∀ {it : Iter graph.Instance} {ms : Vec Colour}, Rest it xs →
      ms.val.length + xs.length ≤ Usize.max →
      ∃ ns, cycles_loop0 it ms = .ok ns ∧ ns.val.length = ms.val.length + xs.length := by
  induction xs with
  | nil =>
    intro it ms tail _
    rw [cycles_loop0,exhausted tail,bind_ok]
    exact ⟨ms,rfl,rfl⟩
  | cons i xs ih =>
    intro it ms tail room
    simp only [List.length_cons] at room ⊢
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨ns,push,eq⟩ := RustM2.push ms .Fresh (by omega)
    have size : ns.val.length = ms.val.length + 1 := by simp [eq]
    obtain ⟨out,run,length⟩ := ih rest (ms := ns) (by omega)
    rw [cycles_loop0,step,bind_ok]
    simp only [uncurry_apply_pair,push,bind_ok]
    exact ⟨out,run,by omega⟩

/-- The loop passes the fields of the scopes one by one. Together they are
the scopes that every place was read from. -/
private theorem swept (ok : Local g s mode V P Q) {xs : List graph.Instance} :
    ∀ {it : Iter graph.Instance} {ms : Vec Colour} {f q}, Rest it xs → (∀ i ∈ xs, V i) →
      ms.val.length = s.order.val.length → P f → Q q →
      ∃ h u, cycles_loop1 it g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f q mode ms =
          .ok (h,u) ∧ P h ∧ Q u := by
  induction xs with
  | nil =>
    intro it ms f q tail _ _ facts queue
    rw [cycles_loop1,exhausted tail,bind_ok]
    exact ⟨f,q,rfl,facts,queue⟩
  | cons i xs ih =>
    intro it ms f q tail ordered size facts queue
    obtain ⟨next,step,rest⟩ := more tail
    have valid := ordered i List.mem_cons_self
    have later := fun j mem => ordered j (List.mem_cons_of_mem i mem)
    obtain ⟨o,seat⟩ := placed (ok.level i valid)
    obtain ⟨c,look,_⟩ := coloured (ms := alloc.vec.Vec.deref ms) seat
      (fun k eq => (ok.slot i valid k (eq ▸ seat)).trans_eq (by rw [deref_val,size]))
    rw [cycles_loop1,step,bind_ok]
    simp only [uncurry_apply_pair]
    rw [look,bind_ok]
    cases c with
    | Visiting | Done =>
      simp only [bind_ok,Bool.false_eq_true,ite_false]
      exact ih rest later size facts queue
    | Fresh =>
      obtain ⟨h,u,ns,run,kept,woken,length⟩ :=
        visited (ms := ms.slice) ok facts queue size valid
      simp only [bind_ok,ite_true,lift,alloc.vec.Vec.deref_mut,uncurry_apply_pair]
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      exact ih rest later length kept woken

end SourceScheduledCycles

open SourceScheduledCycles

/-- The whole check returns and keeps both invariants. Each premise is
about one read, one successor, one edit or one notification. -/
theorem source_scheduled_cycles {g : graph.Graph} {s : scope.Scopes} {mode : Path}
    {V : graph.Instance → Prop} {P : Facts → Prop} {Q : Queue → Prop}
    (ordered : ∀ i ∈ s.order.val, V i)
    (level : ∀ i, V i → i.val < s.levels.val.length)
    (slot : ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      k.val < s.order.val.length)
    (read : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      i.val < f.summaries.val.length)
    (step : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      ∃ n, successor f g i mode = .ok n ∧ ∀ x, n = some x → V x.body)
    (write : ∀ f, P f → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      ∀ a back, Facts.edit f i = .ok (a,back) →
        P (back {a with endpoint := .Refused}) ∧
        P (back {a with surface := .Known i}) ∧
        P (back {a with direct := .Known i}) ∧
        P (back {a with extent := .Endless}) ∧
        P (back {a with returned := true}))
    (notify : ∀ q, Q q → ∀ i, V i → ∀ k, scope.Scopes.place s i = .ok (some k) →
      ∃ u, Queue.changed q s i = .ok u ∧ Q u)
    {f q} (facts : P f) (queue : Q q) :
    ∃ h u, cycles g s f q mode = .ok (h,u) ∧ P h ∧ Q u := by
  have start : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ s.order.val := by simp [Rest]
  have room := s.order.property
  obtain ⟨ms,mark,size⟩ := blank (ms := alloc.vec.Vec.new Colour) start (by simp)
  unfold cycles
  simp only [core.slice.Slice.iter,bind_ok]
  rw [mark,bind_ok]
  exact swept ⟨level,slot,read,step,write,notify⟩ start ordered (by simpa using size) facts queue

end RustM4.Configured
