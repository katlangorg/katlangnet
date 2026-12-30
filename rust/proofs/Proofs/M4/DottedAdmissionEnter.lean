import Proofs.M4.DottedAdmissionMemo

/-! Entering a pending occurrence. A hit closes the occurrence. A fresh
part schedules its own children in their original order. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open Structural ParentGraph

variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {root q : Part}
  {st : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat}
  {v : Validation} {k : Usize} {p : Path} {title : Option graph.Name}
  {label : Option graph.Member} {rest : List Job}

structure Opened (g : graph.Graph) (keep : graph.Instance → Bool) (R : Regions.Store)
    (v : Validation) (rest : List Job) (f : Frame) (fresh : Bool) (u : Validation) : Prop where
  live : Live g keep R u
  cost : Costs v.clock u.clock 349 32
  grown : ∃ xs, u.chains.slots.val = v.chains.slots.val ++ xs
  old : fresh = false → Stack u.todo rest
  next : fresh = true → ∃ cs, HostRules.Below g keep f cs ∧ Waits g f u rest cs

theorem opening (a : Ready z block s d root st keep R w)
    (seen : Seen s.arena keep root ⟨q,p,title⟩) (code : Coded v.chains.slots.val k p)
    (tag : Tagged s.arena label title) (live : Live s.arena keep R v)
    (stack : Stack v.todo rest) (room : rest.length < Usize.max) (enough : Fuel v.clock 349 32) :
    ∃ b u, admission.validation.Validation.enter v s.arena st ⟨q,k,label,0#usize⟩ = .ok u ∧
      Remembers (tracked d root R q) v.visited q 0#usize b u.visited ∧
      Opened s.arena keep R v rest ⟨q,p,title⟩ b u := by
  obtain ⟨normalAt,low⟩ := reachable a seen
  have short : p.length ≤ 300 := by change need z q + p.length ≤ 300 at low; omega
  obtain ⟨there,here⟩ := seen.reached a.wd.table a.wd.here
  have free := enough.weaken (by decide : 0 ≤ 349) (by decide : 3 ≤ 32)
  cases q with
  | Level | Head => cases normalAt
  | Body i =>
    have read := a.wd.table.read _ here
    generalize d.children (.Body i) = arcs at read
    cases read with
    | @body _ bodyAt ms stored props size =>
      have kids : Children s.arena true (.Body i) (bodyEdges bodyAt ms true) := .body stored props size
      obtain ⟨names,named⟩ := names_total (known_members props)
      have direct := a.wd.table.direct _ (List.mem_of_getElem? stored)
      have get : graph.Graph.body s.arena i = .ok bodyAt := (Admit.body_iff ..).mpr stored
      obtain ⟨j,start,code'⟩ : ∃ j, (if core.option.Option.is_some bodyAt.module then Result.ok 0#usize
          else .ok k) = .ok j ∧ Coded v.chains.slots.val j (outside s.arena i p) := by
        have eq : rooted s.arena i = bodyAt.module.isSome := by simp [rooted,body,stored]
        cases shape : bodyAt.module with
        | none =>
          refine ⟨k,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using code
        | some _ =>
          refine ⟨0#usize,by simp [core.option.Option.is_some],?_⟩
          simpa [outside,eq,shape] using Coded.nil
      obtain ⟨b,c,m,run,bill,active,noted⟩ := remember a live there j free
      rw [admission.validation.Validation.enter]
      simp only [get,uncurry_apply_pair,bind_ok,start,run]
      cases b with
      | false =>
        exact ⟨false,_,rfl,noted,active,bill.more (by decide) (by decide),
          ⟨[],by simp⟩,fun _ => stack,by simp⟩
      | true =>
        have at' : Occurs s.arena keep root i p := ⟨title,seen⟩
        obtain ⟨out,ch,h,t,go,fine,more,cap,_,sound⟩ := algorithm a.wd
          (v := {v with visited := c,clock := m}) (x := ⟨.Body i,j,label,0#usize⟩)
          (i := i) (p := p) (n := title) at' tag code' active
        have algo := algorithm_cost a.chart a.wd.field active.contexts at' code' active.capacity short go
        have first : Costs v.clock t 303 15 := bill.thenPay algo
        obtain ⟨proof,good⟩ := sound (first.paid (enough.weaken (by decide) (by decide)))
        cases out with
        | some bad => exact (no_break a.chart ⟨_,stored⟩ proof).elim
        | none =>
          obtain ⟨j',ch',u,ps,add,fine',grow,adv,cap',encoded,_,complete⟩ :=
            extend fine a.wd.field.listing stored (code'.grow more) cap
          have total : Costs v.clock u 349 32 := (first.thenPay (extend_cost add)).more
            (by decide) (by decide)
          have ok := total.paid enough
          rw [complete ok,inside_outside] at encoded
          obtain ⟨todo,push,tasks⟩ := Stack.push stack (.More ⟨.Body i,j',label,0#usize⟩ : Job) room
          obtain ⟨xs,slots'⟩ := more
          obtain ⟨ys,slots''⟩ := grow.slots
          refine ⟨true,{v with visited := c,clock := u,chains := ch',heads := h,error := none,todo := todo},
            ?_,noted,((good.extend fine' grow adv cap' ok).clear).todo todo,total,⟨xs ++ ys,?_⟩,by simp,
            fun _ => ⟨_,.body stored direct kids named,.children rfl rfl encoded tag kids
              ⟨bodyAt,stored,named⟩ tasks⟩⟩
          · simp [direct,go,core.option.Option.is_some,add,push]
          change ch'.slots.val = _
          rw [slots'',slots']
          simp
  | Expr i =>
    obtain ⟨b,c,m,run,bill,active,noted⟩ := remember a live there k free
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b with
    | false =>
      exact ⟨false,_,rfl,noted,active,bill.more (by decide) (by decide),
        ⟨[],by simp⟩,fun _ => stack,by simp⟩
    | true =>
      have kids := a.wd.table.read _ here
      obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Expr i,k,none,0#usize⟩ : Job) room
      exact ⟨true,{v with visited := c,clock := m,todo := u},by simp [push],noted,active.todo u,
        bill.more (by decide) (by decide),⟨[],by simp⟩,by simp,
        fun _ => ⟨_,.expr kids,.children rfl rfl code .none kids rfl tasks⟩⟩
  | Rows i o =>
    obtain ⟨b,c,m,run,bill,active,noted⟩ := remember a live there k free
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b with
    | false =>
      exact ⟨false,_,rfl,noted,active,bill.more (by decide) (by decide),
        ⟨[],by simp⟩,fun _ => stack,by simp⟩
    | true =>
      have kids := a.wd.table.read _ here
      obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Rows i o,k,label,0#usize⟩ : Job) room
      exact ⟨true,{v with visited := c,clock := m,todo := u},by simp [push],noted,active.todo u,
        bill.more (by decide) (by decide),⟨[],by simp⟩,by simp,
        fun _ => ⟨_,.rows kids,.children rfl rfl code tag kids rfl tasks⟩⟩
  | Patterns i =>
    obtain ⟨b,c,m,run,bill,active,noted⟩ := remember a live there k free
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run]
    cases b with
    | false =>
      exact ⟨false,_,rfl,noted,active,bill.more (by decide) (by decide),
        ⟨[],by simp⟩,fun _ => stack,by simp⟩
    | true =>
      exact ⟨true,_,rfl,noted,active,bill.more (by decide) (by decide),⟨[],by simp⟩,by simp,
        fun _ => ⟨[],.patterns,.nothing stack⟩⟩

end RustM4.HostRules.DottedAdmission
