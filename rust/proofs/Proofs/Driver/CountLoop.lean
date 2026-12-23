import Proofs.Driver.CountItems

/-! A nested bundle returns to its own saved parent with the calculated view. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {t : raw.Tree} {a : Point} {v : Reader}

variable {x : Pat} {i : Nat}

variable {view : counts.View} {rows out : counts.Rows} {price n' : Nat} {xs ys : List Known}
  {list spread : Bool} {es : List Term} {parents future : Vec counts.Parent}
  {top : Option Usize}

variable {child : Term} {g : Syntax.Form} {idx : Usize}

variable {bound : Nat} {result : Result (Option Usize)} {answer : Option Known}
  {saved : counts.Parent} {suffix : Vec counts.Parent}

abbrev computeRows := counts.Tree.captured_count_loop

/-- The state reached when a pending child finishes. No recursion on
the parent is needed here, since the traversal resumes its row. -/
def useView (t : raw.Tree) (parents : Vec counts.Parent) (top : Option Usize)
    (view : counts.View) : Result (Option Usize) := do
  match top with
  | none =>
    let k ← counts.View.count view
    .ok (some k)
  | some i =>
    let s := alloc.vec.Vec.deref parents
    let x ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice counts.Parent) s i
    match x with
    | none => .fail .panic
    | some parent =>
      let next ← counts.Rows.include parent.rows view parent.spread
      computeRows t next parents parent.previous

def Evaluated (t : raw.Tree) (parents : Vec counts.Parent) (top : Option Usize)
    (price bound : Nat) (answer : Option Known) (result : Result (Option Usize)) : Prop :=
  match answer with
  | none => result = .ok none
  | some x => ∃ more view, Includes parents more ∧
      more.val.length ≤ parents.val.length + bound ∧ Account view x price ∧
      result = useView t more top view

def frameValue (list : Bool) (xs : List Known) (es : List Term) : Option Known :=
  (positions es).map fun ys => encloseKnown list (xs++ys)

def CountsAt (t : raw.Tree) (rows : counts.Rows) (parents : Vec counts.Parent)
    (top : Option Usize) (xs : List Known) (price : Nat) (es : List Term) :=
  Evaluated t parents top (price + amounts es + 1) (amounts es) (frameValue rows.list xs es)
    (computeRows t rows parents top)

theorem Evaluated.before (ok : Evaluated t future top price bound answer result)
    (keep : Includes parents future)
    (budget : future.val.length + bound ≤ parents.val.length + n') :
    Evaluated t parents top price n' answer result := by
  cases answer with
  | none => exact ok
  | some x =>
    obtain ⟨suffix,v,stable,width,cost,eq⟩ := ok
    exact ⟨suffix,v,fun _ _ g => stable (keep g),width.trans budget,cost,eq⟩

theorem resumeOne (get : future.val[idx.val]? = some saved)
    (done : counts.Rows.include saved.rows view saved.spread = .ok out) :
    useView t future (some idx) view = computeRows t out future saved.previous := by
  simp [useView,readAt,get,done]

theorem rowsOver (h : Totals rows xs price) (watch : Watching t rows [])
    (room : price < Usize.max) : CountsAt t rows parents top xs price [] := by
  obtain ⟨view,run,ok⟩ := h.finish room
  have stop := watch.done
  unfold CountsAt
  simp only [frameValue,positions,Option.map_some,List.append_nil,amounts,terms,bulk_nil,Nat.add_zero]
  refine ⟨parents,view,fun _ _ g => g,le_rfl,ok,?_⟩
  rw [computeRows,counts.Tree.captured_count_loop,stop]
  simp [run,useView]
  cases top <;> rfl

end

/-! One loop iteration checks the source item and carries its spread marker separately. -/

section

variable {t : raw.Tree} {p : Point} {v : Reader}

variable {x : Pat}

variable {value : counts.View} {rows out : counts.Rows} {xs : List Known} {x' : Known}
  {list spread : Bool} {es : List Term} {e : Term} {n : raw.Node} {parents : Vec counts.Parent}
  {top : Option Usize}

variable {child : Term} {f : raw.Form} {g : Syntax.Form} {id : raw.Body}

variable {saved : counts.Parent}

def tickRow (rows : counts.Rows) : counts.Rows :=
  {rows with index := core.num.Usize.saturating_add rows.index 1#usize}

def waitingRow (rows : counts.Rows) (top : Option Usize) (spread : Bool) : counts.Parent :=
  ⟨top,rows,spread⟩

def takeCount (t : raw.Tree) (rows : counts.Rows) (parents : Vec counts.Parent)
    (top : Option Usize) (spread : Bool) (x : Result counts.Item) : Result (Option Usize) := do
  let value ← x
  match value with
  | .Done v =>
    let next ← counts.Rows.include rows v spread
    computeRows t next parents top
  | .Rows child =>
    let more ← alloc.vec.Vec.push parents (waitingRow rows top spread)
    computeRows t child more (some (Arena.fresh parents))
  | .Unknown => Result.ok none

theorem inspectCount (watch : Watching t rows (e::es)) (top : Option Usize)
    (parents : Vec counts.Parent) :
    ∃ (value : Result counts.Item), Assesses t (spreadRow e).1 value ∧
      computeRows t rows parents top =
        takeCount t (tickRow rows) parents top (spreadRow e).2 value := by
  obtain ⟨n,here,saved⟩ := watch.read
  cases saved.read with
  | @node _ x g get read =>
    cases x with
    | mk f loc src d =>
      rw [computeRows,counts.Tree.captured_count_loop,here]
      have known := atCount (Reads.node get read)
      cases read with
      | spread node =>
        refine ⟨_,atCount node,?_⟩
        simp only [Arena.expr get,bind_ok,spreadRow,lift,takeCount]
        rfl
      | _ =>
        refine ⟨_,known,?_⟩
        simp only [Arena.expr get,bind_ok,spreadRow,lift,takeCount]
        rfl

theorem consumedValue (h : certain (spreadRow e).1 = some x') :
    frameValue list xs (e::es) =
      frameValue list (xs ++ gives (spreadRow e).2 x') es := by
  rw [frameValue,positionHead,expansion,h]
  cases p : positions es <;> simp [frameValue,p,List.append_assoc]

theorem unknownValue (h : certain (spreadRow e).1 = none) :
    frameValue list xs (e::es) = none := by
  simp [frameValue,positionHead,expansion,h]

theorem consumedRows (h : Added (tickRow rows) out) (watch : Watching t rows (e::es)) :
    Watching t out es := by
  unfold Watching
  rw [h.id,h.index]
  exact watch.next

end

/-! Directly known items advance one slot and charge their own syntax. -/

section

variable {t : raw.Tree}

variable {x : Pat}

variable {view : counts.View} {rows out : counts.Rows} {price : Nat} {xs : List Known}
  {x' : Known} {list : Bool} {es : List Term} {e : Term} {parents future : Vec counts.Parent}
  {top : Option Usize}

variable {g : Syntax.Form}

def ContinueCount (t : raw.Tree) (rows : counts.Rows) (top : Option Usize)
    (xs : List Known) (price : Nat) (e : Term) (es : List Term) :=
  ∀ (out : counts.Rows) (future : Vec counts.Parent) (x : Known),
    certain (spreadRow e).1 = some x → Added (tickRow rows) out →
    Totals out (xs ++ gives (spreadRow e).2 x) (price + amount e) →
    future.val.length + amounts es ≤ Usize.max →
    CountsAt t out future top (xs ++ gives (spreadRow e).2 x) (price + amount e) es

theorem afterCount (tail : ContinueCount t rows top xs price e es)
    (prefix' : Includes parents future)
    (capacity : parents.val.length + amounts (e::es) ≤ Usize.max)
    (bounded : future.val.length ≤ parents.val.length + amount e)
    (certain' : certain (spreadRow e).1 = some x')
    (added : Added (tickRow rows) out)
    (sum : Totals out (xs ++ gives (spreadRow e).2 x') (price + amount e))
    (eq : computeRows t rows parents top = computeRows t out future top) :
    CountsAt t rows parents top xs price (e::es) := by
  rw [amounts_cons] at capacity
  have final := tail out future x' certain' added sum (by omega)
  unfold CountsAt at *
  rw [eq,consumedValue certain',amounts_cons,←Nat.add_assoc]
  have same : out.list = rows.list := added.list
  rw [same] at final
  apply final.before prefix'
  omega

theorem directCount (tail : ContinueCount t rows top xs price e es)
    (capacity : parents.val.length + amounts (e::es) ≤ Usize.max)
    (room : price + amounts (e::es) < Usize.max)
    (h : Totals rows xs price)
    (certain' : certain (spreadRow e).1 = some x')
    (cost : Account view x' (amount (spreadRow e).1))
    (eq : computeRows t rows parents top =
      takeCount t (tickRow rows) parents top (spreadRow e).2 (.ok (.Done view))) :
    CountsAt t rows parents top xs price (e::es) := by
  rw [amounts_cons] at room
  have next : Totals (tickRow rows) xs price := h.step _
  obtain ⟨out,run,added,sum⟩ :=
    next.more (cost.weaken (openingAmount e)) (by omega) (spreadRow e).2
  apply afterCount tail (fun _ _ g => g) capacity (by omega) certain' added sum
  rw [eq,takeCount,bind_ok]
  simp [run]

end

/-! Resuming a nested row uses its original frame and bounds the complete suspended-parent vector. -/

section

variable {t : raw.Tree}

variable {view : counts.View} {rows out : counts.Rows} {price : Nat} {xs : List Known}
  {list : Bool} {es os : List Term} {e : Term} {b : raw.Bundle} {parents : Vec counts.Parent}
  {top : Option Usize}

variable {g : Syntax.Form}

variable {bound : Nat} {result : Result (Option Usize)} {suffix : Vec counts.Parent}

def waitingOn (rows : counts.Rows) (top : Option Usize) (e : Term) :=
  waitingRow (tickRow rows) top (spreadRow e).2

theorem nestedCount (tail : ContinueCount t rows top xs price e es)
    (capacity : parents.val.length + amounts (e::es) ≤ Usize.max)
    (room : price + amounts (e::es) < Usize.max)
    (h : Totals rows xs price)
    (known : certain (spreadRow e).1 = (positions os).map (encloseKnown list))
    (depth : amounts os < amount (spreadRow e).1)
    (eq : computeRows t rows parents top =
      takeCount t (tickRow rows) parents top (spreadRow e).2 (.ok (.Rows (freshRows b list))))
    (space : parents.val.length < Usize.max)
    (evaluation : CountsAt t (freshRows b list)
      (Arena.snoc parents (waitingOn rows top e) space)
      (some (Arena.fresh parents)) [] 0 os) :
    CountsAt t rows parents top xs price (e::es) := by
  let parent := waitingOn rows top e
  let pushed := Arena.snoc parents parent space
  have step : computeRows t rows parents top =
      computeRows t (freshRows b list) pushed (some (Arena.fresh parents)) := by
    rw [eq]
    simp [takeCount,Arena.append _ _ space,pushed,parent,waitingOn]
  have budget := depth.trans_le (openingAmount e)
  rw [amounts_cons] at room
  have size : pushed.val.length = parents.val.length+1 := by simp [pushed,Arena.list]
  cases val : positions os with
  | none =>
    rw [val,Option.map_none] at known
    have result : computeRows t (freshRows b list) pushed (some (Arena.fresh parents)) =
        .ok none := by
      unfold CountsAt frameValue at evaluation
      rw [val,Option.map_none] at evaluation
      exact evaluation
    rw [CountsAt,unknownValue known]
    exact step.trans result
  | some children =>
    rw [val,Option.map_some] at known
    have eval : Evaluated t pushed (some (Arena.fresh parents)) (amounts os+1) (amounts os)
        (some (encloseKnown list children))
        (computeRows t (freshRows b list) pushed (some (Arena.fresh parents))) := by
      unfold CountsAt frameValue at evaluation
      simpa only [val,Option.map_some,List.nil_append,Nat.zero_add,freshRows] using evaluation
    obtain ⟨suffix,view,keep,bound,cost,result⟩ := eval
    have enough : amounts os+1 ≤ amount e := budget
    have next : Totals (tickRow rows) xs price := h.step _
    obtain ⟨out,run,added,sum⟩ := next.more (cost.weaken enough) (by omega) (spreadRow e).2
    have get : suffix.val[(Arena.fresh parents).val]? = some parent :=
      keep (Arena.newest parents parent space)
    have old : Includes parents suffix := fun _ _ g => keep (Arena.earlier g parent space)
    have resume := resumeOne (t := t) (view := view) (out := out) get run
    exact afterCount tail old capacity (by omega) known added sum
      (step.trans (result.trans resume))

end

/-! The actual iterative count computation terminates and agrees with the independent deconstruction prediction. -/

section

variable {t : raw.Tree}

variable {x : Pat}

variable {view value : counts.View} {rows out : counts.Rows} {price : Nat} {xs : List Known}
  {list : Bool} {es os : List Term} {e : Term} {b : raw.Bundle} {n : raw.Node}
  {parents future : Vec counts.Parent} {top : Option Usize}

variable {id : raw.Body}

variable {bound : Nat} {result : Result (Option Usize)}

theorem writtenRows {rows : counts.Rows} {xs : List Known} {price : Nat}
    {parents : Vec counts.Parent} (es : List Term)
    (watch : Watching t rows es) (h : Totals rows xs price)
    (capacity : parents.val.length + amounts es ≤ Usize.max)
    (room : price + amounts es < Usize.max) (top : Option Usize) :
    CountsAt t rows parents top xs price es := by
  cases es with
  | nil => exact rowsOver h watch (by omega)
  | cons e es =>
    have positive' := positive e
    have cap := capacity
    have left := room
    rw [amounts_cons] at cap left
    have next : ContinueCount t rows top xs price e es := by
      intro out future x known added sum bound
      exact writtenRows es (consumedRows added watch) sum bound (by omega) top
    obtain ⟨value,assess,run⟩ := inspectCount watch top parents
    cases assess with
    | unknown no =>
      rw [CountsAt,unknownValue no]
      change computeRows t rows parents top = .ok none
      simp [run,takeCount]
    | done sure checked => exact directCount next capacity room h sure checked run
    | @inside id list os known read depth =>
      have space : parents.val.length < Usize.max := by omega
      have less := depth.trans_le (openingAmount e)
      have nested := writtenRows (parents := Arena.snoc parents (waitingOn rows top e) space)
        os (watchRows read list) (initialTotal id list)
        (by simp [Arena.list];omega) (by omega) (some (Arena.fresh parents))
      exact nestedCount next capacity room h known depth run space nested
termination_by amounts es
decreasing_by all_goals subst_vars; rw [amounts_cons]; omega

theorem capturedCount (h : Reads t (.bundle b) (.rows es))
    (room : amounts es < Usize.max) :
    ∃ actual, counts.Tree.captured_count t b = .ok actual ∧
      actual.map UScalar.val = predictedCount es := by
  let parents := alloc.vec.Vec.new counts.Parent
  have cap : parents.val.length + amounts es ≤ Usize.max := by simpa [parents,alloc.vec.Vec.new] using room.le
  have result := writtenRows es (watchRows h false) (initialTotal b false) cap (by omega) none
  have step : counts.Tree.captured_count t b = computeRows t (freshRows b false) parents none := by
    simp [counts.Tree.captured_count,counts.Rows.new,computeRows,freshRows,parents]
  rw [step]
  unfold CountsAt frameValue at result
  cases eq : positions es with
  | none =>
    rw [eq,Option.map_none] at result
    exact ⟨none,result,by simp [predictedCount,eq]⟩
  | some xs =>
    rw [eq,Option.map_some,List.nil_append] at result
    obtain ⟨more,view,_,_,charge,run⟩ := result
    obtain ⟨n,read,len,_⟩ := charge.width
    exact ⟨some n,by simp [run,useView,read],by simp [predictedCount,eq,len,encloseKnown,freshRows]⟩

end

end RustM3.Driver
