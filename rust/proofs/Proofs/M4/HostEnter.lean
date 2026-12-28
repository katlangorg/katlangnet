import Proofs.M4.HostStep

/-! Entering one part. A visit can exhaust its budget, reuse a settled
result, refuse a part, or schedule the children. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Finishes Surveyed Marked)

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}
  {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat} {v z : Validation}
  {i : graph.Instance} {p : Path} {n : Option graph.Name} {rest : List Job} {k r : Usize}
  {slots : List admission.aliases.Level} {marks : scope.Index Unit} {q : Part}

/-- The occurrences below an entered part that are still to be judged. -/
inductive Waits (g : graph.Graph) (f : Frame) (z : Validation) (rest : List Job) :
    List Frame → Prop where
  | nothing : Stack z.todo rest → Waits g f z rest []
  | children {y : Point} {q names n arcs} : y.part = f.part → y.index = 0#usize →
      Coded z.chains.slots.val y.context q → Tagged g y.label n → Children g true f.part arcs →
      Owner g f.part names → Stack z.todo (.More y :: rest) →
      Waits g f z rest (below q names n arcs)

inductive Entered (g : graph.Graph) (d : Network) (root : Part) (keep : graph.Instance → Bool) (R : Regions.Store)
    (v : Validation) (f : Frame) (rest : List Job) (z : Validation) : Prop where
  | limit : Account g z.clock → z.clock.failure ≠ none → Entered g d root keep R v f rest z
  | again {r : Usize} : Visited v.visited f.part r →
      Placed g R v.chains.slots.val f.part r f.path →
      (∀ q r, Visited v.visited q r → Visited z.visited q r) →
      (∀ q r, Visited z.visited q r → Visited v.visited q r) →
      Live g keep R z → Stack z.todo rest → z.chains = v.chains →
      Saved g d root f.part f.path z.chains.slots.val z.visited → Entered g d root keep R v f rest z
  | refused {bad : admission.Verdict} : Account g z.clock → z.clock.failure = none → z.error = some bad →
      Fault g keep f (some bad) → Entered g d root keep R v f rest z
  | opened {r : Usize} {cs : List Frame} : Fault g keep f none → Below g keep f cs → Waits g f z rest cs →
      Live g keep R z → (∃ more, z.chains.slots.val = v.chains.slots.val ++ more) →
      (∀ q r', Visited v.visited q r' → Visited z.visited q r') →
      (∀ q r', Visited z.visited q r' →
        Visited v.visited q r' ∨ (q = f.part ∧ r' = r)) →
      Placed g R z.chains.slots.val f.part r f.path →
      Saved g d root f.part f.path z.chains.slots.val z.visited → Entered g d root keep R v f rest z

theorem Live.clear (h : Live g keep R v) : Live g keep R {v with error := none} :=
  ⟨h.contexts,h.capacity,h.known,h.heads,h.memo,h.regions,rfl,h.clean,h.charged⟩

private theorem lookup (wd : World g d root s keep R w) {path : Path} {title : Option graph.Name}
    (seen : Seen g keep root ⟨q,path,title⟩) (live : Live g keep R v) (stack : Stack v.todo rest)
    (code : Coded v.chains.slots.val k p) (included : ∀ i ∈ p, i ∈ path)
    (answers : ∀ n, Regions.Incoming g R q n → lexical g n path = lexical g n p)
    (retain : ∀ c, Saved g d root q p v.chains.slots.val c →
      Saved g d root q path v.chains.slots.val c) :
    ∃ b c m, admission.validation.Validation.first v s q k =
      .ok (b,{v with visited := c,clock := m}) ∧
      (b = false → Entered g d root keep R v ⟨q,path,title⟩ rest {v with visited := c,clock := m}) ∧
      (b = true → Live g keep R {v with visited := c,clock := m} ∧
        Saved g d root q path v.chains.slots.val c ∧
        ∃ r, Placed g R v.chains.slots.val q r path ∧ Noted v.visited q r true c) := by
  have known := known_path wd.table wd.here wd.survey seen
  have reg : Regions.Storage g d root v.regions s.after.val := live.regions.symm ▸ wd.storage
  have there := (seen.reached wd.table wd.here).1
  obtain ⟨b,c,m,run,h⟩ := first wd.survey reg live.memo live.clean there
    (by rw [live.regions]; exact wd.names q there) (fun i mem => known _ (included i mem)) code
  have pass (ok : m.failure = none) :
      ∃ r, Placed g R v.chains.slots.val q r path ∧ Noted v.visited q r b c := by
    obtain ⟨r,⟨a,read,eq⟩,noted,_⟩ := h.answer ok
    rw [live.regions] at eq
    exact ⟨r,⟨a,read,fun n use => (answers n use).trans (eq n use)⟩,noted.noted⟩
  refine ⟨b,c,m,run,?_,?_⟩
  · intro no
    by_cases ok : m.failure = none
    · obtain ⟨r,placed,noted⟩ := pass ok
      refine .again (noted.old no) placed noted.kept ?_ (live.advance h.advances ok h.visited) stack rfl
        (retain _ (h.saved ok))
      intro q' r' hit
      rcases noted.back _ _ hit with prior|⟨rfl,rfl⟩
      · exact prior
      · exact noted.old no
    exact .limit (h.advances.charge live.charged) ok
  · intro yes
    have ok := h.more yes
    exact ⟨live.advance h.advances ok h.visited,retain _ (h.saved ok),yes ▸ pass ok⟩

theorem enter (wd : World g d root s keep R w) {q : Part} {path : Path}
    {title : Option graph.Name} {context : admission.aliases.Scope} {label : Option graph.Member}
    (seen : Seen g keep root ⟨q,path,title⟩) (code : Coded v.chains.slots.val context path)
    (tag : Tagged g label title) (live : Live g keep R v) (stack : Stack v.todo rest)
    (room : rest.length < Usize.max) :
    ∃ z, admission.validation.Validation.enter v g s ⟨q,context,label,0#usize⟩ = .ok z ∧
      Entered g d root keep R v ⟨q,path,title⟩ rest z := by
  have node : q ∈ d.nodes := (seen.reached wd.table wd.here).2
  cases q with
  | Body i =>
    have read := wd.table.read _ node
    generalize d.children (.Body i) = arcs at read
    cases read with
    | @body _ a ms stored props size =>
      have kids : Children g true (.Body i) (bodyEdges a ms true) := .body stored props size
      obtain ⟨names,named⟩ := names_total (known_members props)
      have direct := wd.table.direct _ (List.mem_of_getElem? stored)
      have get : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
      obtain ⟨k,start,code'⟩ : ∃ k, (if core.option.Option.is_some a.module then Result.ok 0#usize
          else .ok context) = .ok k ∧ Coded v.chains.slots.val k (outside g i path) := by
        have eq : rooted g i = a.module.isSome := by simp [rooted,body,stored]
        cases shape : a.module with
        | none =>
          refine ⟨context,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using code
        | some _ =>
          refine ⟨0#usize,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using Coded.nil
      obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code'
        (by
          intro a mem
          unfold outside at mem
          split at mem
          · cases mem
          · exact mem)
        (by intro n need; have no : rooted g i ≠ true := need.1; simp [outside,no])
        (fun _ h => h.outside)
      cases b with
      | false =>
        refine ⟨_,?_,twice rfl⟩
        rw [admission.validation.Validation.enter]
        simp only [get,uncurry_apply_pair,bind_ok,start,run,Bool.false_eq_true,↓reduceIte]
      | true =>
        obtain ⟨active,saved,r,placed,noted⟩ := once rfl
        obtain ⟨out,ch,h,t,go,fine,more,cap,paid,sound⟩ := algorithm wd
          (v := {v with visited := c,clock := m}) (x := ⟨.Body i,k,label,0#usize⟩)
          (i := i) (p := path) (n := title) ⟨title,seen⟩ tag code' active
        cases out with
        | some bad =>
          refine ⟨{v with visited := c,clock := t,chains := ch,heads := h,error := some bad},?_,?_⟩
          · rw [admission.validation.Validation.enter]
            simp only [get,uncurry_apply_pair,bind_ok,start,run,↓reduceIte,direct,Bool.false_eq_true,go]
            simp [core.option.Option.is_some]
          by_cases ok : t.failure = none
          · exact .refused paid ok rfl (.body stored direct (sound ok).1)
          exact .limit paid ok
        | none =>
          obtain ⟨k',ch',u,ps,add,fine',grow,adv,cap',encoded,_,complete⟩ :=
            extend fine wd.field.listing stored (code'.grow more) cap
          obtain ⟨todo,push,tasks⟩ := Stack.push stack (.More ⟨.Body i,k',label,0#usize⟩ : Job) room
          refine ⟨{v with visited := c,clock := u,chains := ch',heads := h,error := none,todo := todo},?_,?_⟩
          · rw [admission.validation.Validation.enter]
            simp only [get,uncurry_apply_pair,bind_ok,start,run,↓reduceIte,direct,Bool.false_eq_true,go]
            simp [core.option.Option.is_some,add,push]
          by_cases ok : u.failure = none
          · obtain ⟨breaks,good⟩ := sound (adv.clean ok)
            rw [complete ok,inside_outside] at encoded
            obtain ⟨more,slots'⟩ := more
            obtain ⟨more',slots''⟩ := grow.slots
            have all : ch'.slots.val = v.chains.slots.val ++ (more ++ more') := by
              rw [slots'',slots']
              simp
            exact .opened (r := r) (.body stored direct breaks) (.body stored direct kids named)
              (.children rfl rfl encoded tag kids ⟨a,stored,named⟩ tasks)
              (((good.extend fine' grow adv cap' ok).clear).todo todo)
              ⟨_,all⟩ noted.kept noted.back (placed.grow ⟨_,all⟩)
              (saved.grow ⟨_,all⟩ (fun _ _ h => h))
          exact .limit (adv.charge paid) ok
  | Level y =>
    have read := wd.table.read _ node
    generalize d.children (.Level y) = arcs at read
    cases read with
    | @level _ l a ms level stored props size =>
      have kids : Children g true (.Level y) (levelEdges a ms true) := .level level stored props size
      obtain ⟨names,named⟩ := names_total (known_members props)
      obtain ⟨vs,climb,short⟩ := climb_total wd.table wd.survey.finished wd.nodes y (wd.after seen)
      obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code (fun _ x => x)
        (fun _ _ => rfl) (fun _ h => h)
      cases b with
      | false =>
        refine ⟨_,?_,twice rfl⟩
        rw [admission.validation.Validation.enter]
        simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
      | true =>
        obtain ⟨active,saved,r,placed,noted⟩ := once rfl
        obtain ⟨k',ch,t,go,fine,grow,adv,cap,code'⟩ := host wd.field.listing climb
          (short.trans s.after.property) active.contexts active.capacity
        obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Level y,k',none,0#usize⟩ : Job) room
        refine ⟨{v with visited := c,clock := t,chains := ch,todo := u},?_,?_⟩
        · rw [admission.validation.Validation.enter]
          simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte,go,push]
        by_cases ok : t.failure = none
        · exact .opened (r := r) (.other (by simp)) (.level level stored kids named climb.around)
            (.children rfl rfl (code' ok) .none kids ⟨l,a,level,stored,named⟩ tasks)
            ((active.extend fine grow adv cap ok).todo u) grow.slots noted.kept noted.back (placed.grow grow.slots)
            (saved.grow grow.slots (fun _ _ h => h))
        exact .limit (adv.charge active.charged) ok
  | Expr e =>
    obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code (fun _ x => x)
        (fun _ _ => rfl) (fun _ h => h)
    cases b with
    | false =>
      refine ⟨_,?_,twice rfl⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
    | true =>
      obtain ⟨active,saved,r,placed,noted⟩ := once rfl
      have kids := wd.table.read _ node
      obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Expr e,context,none,0#usize⟩ : Job) room
      refine ⟨{v with visited := c,clock := m,todo := u},?_,
        .opened (r := r) (.other (by simp)) (.expr kids) (.children rfl rfl code .none kids rfl tasks)
          (active.todo u) ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte,push]
  | Rows e o =>
    obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code (fun _ x => x)
        (fun _ _ => rfl) (fun _ h => h)
    cases b with
    | false =>
      refine ⟨_,?_,twice rfl⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
    | true =>
      obtain ⟨active,saved,r,placed,noted⟩ := once rfl
      have kids := wd.table.read _ node
      obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Rows e o,context,label,0#usize⟩ : Job) room
      refine ⟨{v with visited := c,clock := m,todo := u},?_,
        .opened (r := r) (.other (by simp)) (.rows kids) (.children rfl rfl code tag kids rfl tasks)
          (active.todo u) ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte,push]
  | Head e =>
    obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code (fun _ x => x)
        (fun _ _ => rfl) (fun _ h => h)
    cases b with
    | false =>
      refine ⟨_,?_,twice rfl⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
    | true =>
      obtain ⟨active,saved,r,placed,noted⟩ := once rfl
      refine ⟨{v with visited := c,clock := m},?_,
        .opened (r := r) (.other (by simp)) .head (.nothing stack)
          active ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte]
  | Patterns e =>
    obtain ⟨b,c,m,run,twice,once⟩ := lookup wd seen live stack code (fun _ x => x)
        (fun _ _ => rfl) (fun _ h => h)
    cases b with
    | false =>
      refine ⟨_,?_,twice rfl⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
    | true =>
      obtain ⟨active,saved,r,placed,noted⟩ := once rfl
      refine ⟨{v with visited := c,clock := m},?_,
        .opened (r := r) (.other (by simp)) .patterns (.nothing stack)
          active ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte]

end RustM4.HostRules
