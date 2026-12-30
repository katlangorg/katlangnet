import Proofs.M4.HostAlgorithmCost

/-! Entering a job can finish with an error, reuse an earlier key
or open a new group of children. The continuation in each case
retains a clean meter and a bound for the actual remaining jobs. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

variable {rest : List Job}

inductive Opened (plan : Plan g d root s keep R names keys places height steps)
    (v : Validation) (f : Frame) (rest : List Job) (ps : List Part)
    (n rank : Nat) (z : Validation) : Prop where
  | refused : z.clock.failure = none → z.error ≠ none →
      Opened plan v f rest ps n rank z
  | again : Live g keep R z → Stack z.todo rest → z.chains = v.chains →
      Ledger plan z ps n rank → Opened plan v f rest ps n rank z
  | visit {cs : List Frame} : HostRules.Below g keep f cs → Waits g f z rest cs →
      Live g keep R z → (∃ extra, z.chains.slots.val = v.chains.slots.val ++ extra) →
      Ledger plan z (destinations d f.part ++ ps)
        (n + schedule d (names.length * height) f.part) rank →
      Opened plan v f rest ps n rank z

theorem Ledger.clean (h : Ledger plan v ps n rank) : v.clock.failure = none :=
  h.available.1.clean

theorem Fresh.plain (h : Fresh plan v q ps n rank) (todo : walk.Pending Job) :
    Ledger plan {v with todo} (destinations d q ++ ps)
      (n + schedule d (names.length * height) q) rank :=
  h.finish rfl rfl ((Pays.zero _).increase (Nat.zero_le _) (Nat.zero_le _)) (.refl _)

theorem Plan.enter_cost (plan : Plan g d root s keep R names keys places height steps)
    {context : Usize} (seen : Seen g keep root ⟨q,path,title⟩)
    (code : Coded v.chains.slots.val context path) (tag : Tagged g label title)
    (live : Live g keep R v) (stack : Stack v.todo rest) (room : rest.length < Usize.max)
    (funds : Ledger plan v (q::ps) (n + names.length * height) rank) :
    ∃ z, admission.validation.Validation.enter v g s ⟨q,context,label,0#usize⟩ = .ok z ∧
      Opened plan v ⟨q,path,title⟩ rest ps n rank z := by
  have wd := plan.world
  have node : q ∈ d.nodes := (seen.reached wd.table wd.here).2
  cases q with
  | Body i =>
    have read := wd.table.read _ node
    generalize d.children (.Body i) = arcs at read
    cases read with
    | @body _ a ms stored props size =>
      have kids : Children g true (.Body i) (bodyEdges a ms true) := .body stored props size
      obtain ⟨localNames,named⟩ := names_total (known_members props)
      have direct := wd.table.direct _ (List.mem_of_getElem? stored)
      have get : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
      obtain ⟨j,start,code'⟩ : ∃ j, (if core.option.Option.is_some a.module then Result.ok 0#usize
          else .ok context) = .ok j ∧ Coded v.chains.slots.val j (outside g i path) := by
        have eq : rooted g i = a.module.isSome := by simp [rooted,body,stored]
        cases shape : a.module with
        | none =>
          refine ⟨context,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using code
        | some _ =>
          refine ⟨0#usize,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using Coded.nil
      have sub : outside g i path <:+ path := by unfold outside; split <;> simp
      obtain ⟨b,c,m,run,active,twice,once⟩ := plan.lookup seen live code' sub
        (fun _ cut => cut_reset cut) funds
      rw [admission.validation.Validation.enter]
      simp only [get,uncurry_apply_pair,bind_ok,start,run]
      cases b
      · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
      have at' : Occurs g keep root i path := ⟨title,seen⟩
      obtain ⟨out,ch,h,t,go,fine,more,cap,_,sound⟩ := algorithm wd
        (v := {v with visited := c,clock := m}) (x := ⟨.Body i,j,label,0#usize⟩)
        (i := i) (p := path) (n := title) at' tag code' active
      obtain ⟨clean,paid⟩ := (once rfl).algorithm active at' code' go
      cases out with
      | some bad =>
        refine ⟨{v with visited := c,clock := t,chains := ch,heads := h,error := some bad},
          ?_,.refused clean (by simp)⟩
        simp [direct,go,core.option.Option.is_some]
      | none =>
        obtain ⟨j',ch',u,ps',add,fine',grow,adv,cap',encoded,_,complete⟩ :=
          extend fine wd.field.listing stored (code'.grow more) cap
        obtain ⟨todo,push,tasks⟩ := Stack.push stack (.More ⟨.Body i,j',label,0#usize⟩ : Job) room
        obtain ⟨xs,slots'⟩ := more
        obtain ⟨ys,slots''⟩ := grow.slots
        have all : ch'.slots.val = v.chains.slots.val ++ (xs ++ ys) := by
          rw [slots'',slots']
          simp
        let z := {v with visited := c,clock := u,chains := ch',heads := h,error := none,todo := todo}
        have rest' := paid rfl (u := z) rfl rfl ⟨_,all⟩ grow (extend_cost add)
        have ok : u.failure = none := rest'.clean
        rw [complete ok,inside_outside] at encoded
        have good := (sound clean).2
        refine ⟨z,?_,.visit (.body stored direct kids named)
          (.children rfl rfl encoded tag kids ⟨a,stored,named⟩ tasks)
          (((good.extend fine' grow adv cap' ok).clear).todo todo) ⟨_,all⟩ rest'⟩
        simp [direct,go,core.option.Option.is_some,add,push,z]
  | Level y =>
    have read := wd.table.read _ node
    generalize d.children (.Level y) = arcs at read
    cases read with
    | @level _ l a ms level stored props size =>
      have kids : Children g true (.Level y) (levelEdges a ms true) := .level level stored props size
      obtain ⟨localNames,named⟩ := names_total (known_members props)
      obtain ⟨vs,rise,short⟩ := climb_total wd.table wd.survey.finished wd.nodes y (wd.after seen)
      obtain ⟨b,c,m,run,active,twice,once⟩ := plan.lookup seen live code (by simp)
        (fun _ cut => cut) funds
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run]
      cases b
      · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
      obtain ⟨j,ch,t,go,fine,grow,adv,cap,code'⟩ := host wd.field.listing rise
        (short.trans s.after.property) active.contexts active.capacity
      obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Level y,j,none,0#usize⟩ : Job) room
      let z := {v with visited := c,clock := t,chains := ch,todo := u}
      have paid := (once rfl).finish (z := z) rfl rfl ((host_cost rise go).increase
        (by simp [armWork,parentWork]) (by simp [parentWork])) grow
      have ok : t.failure = none := paid.clean
      refine ⟨z,?_,.visit (.level level stored kids named rise.around)
        (.children rfl rfl (code' ok) .none kids ⟨l,a,level,stored,named⟩ tasks)
        ((active.extend fine grow adv cap ok).todo u) grow.slots paid⟩
      simp [go,push,z]
  | Expr e =>
    obtain ⟨b,c,m,run,active,twice,once⟩ :=
      plan.lookup seen live code (by simp) (fun _ cut => cut) funds
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b
    · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
    have kids := wd.table.read _ node
    obtain ⟨u,push,tasks⟩ := Stack.push stack
      (.More ⟨.Expr e,context,none,0#usize⟩ : Job) room
    exact ⟨{v with visited := c,clock := m,todo := u},by simp [push],
      .visit (.expr kids) (.children rfl rfl code .none kids rfl tasks)
        (active.todo u) ⟨[],by simp⟩ ((once rfl).plain u)⟩
  | Rows e o =>
    obtain ⟨b,c,m,run,active,twice,once⟩ :=
      plan.lookup seen live code (by simp) (fun _ cut => cut) funds
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b
    · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
    have kids := wd.table.read _ node
    obtain ⟨u,push,tasks⟩ := Stack.push stack
      (.More ⟨.Rows e o,context,label,0#usize⟩ : Job) room
    exact ⟨{v with visited := c,clock := m,todo := u},by simp [push],
      .visit (.rows kids) (.children rfl rfl code tag kids rfl tasks)
        (active.todo u) ⟨[],by simp⟩ ((once rfl).plain u)⟩
  | Head e =>
    obtain ⟨b,c,m,run,active,twice,once⟩ :=
      plan.lookup seen live code (by simp) (fun _ cut => cut) funds
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b
    · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
    exact ⟨_,rfl,.visit .head (.nothing stack) active ⟨[],by simp⟩ ((once rfl).plain v.todo)⟩
  | Patterns e =>
    obtain ⟨b,c,m,run,active,twice,once⟩ :=
      plan.lookup seen live code (by simp) (fun _ cut => cut) funds
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b
    · exact ⟨_,rfl,.again active stack rfl (twice rfl)⟩
    exact ⟨_,rfl,.visit .patterns (.nothing stack) active ⟨[],by simp⟩ ((once rfl).plain v.todo)⟩

end RustM4.HostRules.Allowance
