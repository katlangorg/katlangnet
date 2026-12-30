import Proofs.M4.DottedAdmissionStep

/-! A chase may open the one alias and land on a non-alias. Beyond
that point the generated loop cannot spend or reserve any further units. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open Structural Ownership

variable {z : Size} {block : Bool} {s : host.Submission} {g : graph.Graph}
  {st : admission.order.Order} {c d : Chains} {m t : Meter} {k i : Usize} {p : Path}
  {keep : graph.Instance → Bool} {here : graph.Instance → Path → Prop}

private theorem terminal {tab locs out} :
    admission.aliases.Chains.chase_loop0 none c g st m tab locs out = .ok (c,m,locs,out) := by
  rw [admission.aliases.Chains.chase_loop0.eq_def]

private theorem at_end {tab locs out l x}
    (stored : ∀ location, l = some location → ∃ a, body g location.id = some a)
    (lands : Lands g here c.slots.val x l)
    (stop : ∀ y, x = some y → target g y.id = none) :
    admission.aliases.Chains.chase_loop0 l c g st m tab locs out = .ok (c,m,locs,out) := by
  cases lands with
  | none => exact terminal
  | @some i p k code at' =>
    obtain ⟨a,get⟩ := stored _ rfl
    have read := (Admit.body_iff ..).mpr get
    rw [admission.aliases.Chains.chase_loop0.eq_def]
    simp only [read,bind_ok]
    have eq := stop _ rfl
    cases kind : a.kind
    case Alias => simp [target,get,kind] at eq
    all_goals exact terminal

private theorem chase_loop_cost (h : familyChart z block s) (f : Field s.arena st keep here)
    (ctx : Contexts c) (at' : here i p)
    (code : Coded c.slots.val k (outside s.arena i p))
    (cap : c.slots.val.length ≤ m.storage.val) (depth : p.length ≤ 300)
    {tab locs locs' out}
    (run : admission.aliases.Chains.chase_loop0 (some ⟨k,i⟩) c s.arena st m tab locs none =
      .ok (d,t,locs',out)) : Costs m t 303 12 := by
  obtain ⟨a,get⟩ := f.stored at'
  have read := (Admit.body_iff ..).mpr get
  rw [admission.aliases.Chains.chase_loop0.eq_def] at run
  simp only [read,bind_ok] at run
  rcases (h.scopes _ _ get).kind with written|⟨n,kind,pos⟩
  · simp only [written,terminal] at run
    cases Result.ok_injective run
    exact (Costs.same _).more (by decide) (by decide)
  have tar : target s.arena i = some n := by simp [target,get,kind]
  simp only [kind] at run
  obtain ⟨o,_,run⟩ := RustM4.returned run
  cases o with
  | some _ =>
    simp only [core.option.Option.is_none,terminal] at run
    cases Result.ok_injective run
    exact (Costs.same _).more (by decide) (by decide)
  | none =>
    obtain ⟨amt,scale,eq⟩ := doubled budget.ENTRY (by simp [budget.ENTRY]; scalar_tac)
    obtain ⟨ok,w,alloc,adv,iff,_⟩ := allocated m amt
    have cost : Costs m w 0 6 := by simpa [eq,budget.ENTRY] using retain alloc
    intro x y enough
    have yes := iff.mpr (cost.paid (enough.weaken (by omega) (by omega)))
    subst ok
    obtain ⟨_,u,bill,moved,_,_⟩ := charged w 1#usize
    have paid : Costs m u 1 6 := cost.thenPay (spend bill)
    simp only [core.option.Option.is_none,↓reduceIte,scale,bind_ok,alloc,uncurry_apply_pair,bill] at run
    obtain ⟨⟨b,_⟩,_,run⟩ := RustM4.returned run
    cases b with
    | false =>
      obtain ⟨_,_,run⟩ := RustM4.returned run
      rw [terminal] at run
      cases Result.ok_injective run
      exact paid x y (enough.weaken (by omega) (by omega))
    | true =>
      obtain ⟨_,_,run⟩ := RustM4.returned run
      obtain ⟨r,c',m',q,add,ok',_,_,cap',code',sub,yes⟩ :=
        extend ctx f.listing get code (cap.trans (adv.size.trans moved.size))
      rw [inside_outside] at sub yes
      have short : q.length ≤ 301 := by
        have len := sub.length_le
        unfold inside outside at len
        split_ifs at len <;> (try simp only [List.length_cons,List.length_nil] at len) <;> omega
      obtain ⟨l,c'',t',hop,_,_,_,_,stored,answer⟩ := step f ok' at' tar code' sub yes cap'
      have used := (paid.thenPay (extend_cost add)).thenPay (step_cost h tar code' hop)
      have left := used x y (enough.weaken (by omega) (by omega))
      obtain ⟨v,den,lands⟩ := answer left.clean
      obtain ⟨_,_,_,_,safe,last⟩ := safe_target h pos (inside s.arena keep i p) keep
      cases denotes_same den safe
      simp only [add,bind_ok,uncurry_apply_pair,hop,at_end stored lands last] at run
      cases Result.ok_injective run
      exact left

private theorem chase_cost (h : familyChart z block s) (f : Field s.arena st keep here)
    (ctx : Contexts c) (at' : here i p)
    (code : Coded c.slots.val k (outside s.arena i p))
    (cap : c.slots.val.length ≤ m.storage.val) (depth : p.length ≤ 300)
    {out} (run : admission.aliases.Chains.chase c s.arena st k i m = .ok (out,d,t)) :
    Costs m t 303 12 := by
  rw [admission.aliases.Chains.chase] at run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := RustM4.returned run
  have cost := chase_loop_cost h f ctx at' code cap depth loop
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨_,_,run⟩ := RustM4.returned run
    obtain ⟨_,_,run⟩ := RustM4.returned run
    cases Result.ok_injective run
    exact cost
  cases Result.ok_injective run
  exact cost

theorem check_cost (h : familyChart z block s) (f : Field s.arena st keep here)
    (ctx : Contexts c) (at' : here i p)
    (code : Coded c.slots.val k (outside s.arena i p))
    (cap : c.slots.val.length ≤ m.storage.val) (depth : p.length ≤ 300)
    {out} (run : admission.aliases.Chains.check c s.arena st k i m = .ok (out,d,t)) :
    Costs m t 303 12 := by
  obtain ⟨a,get⟩ := f.stored at'
  rw [admission.aliases.Chains.check,(Admit.body_iff ..).mpr get,bind_ok] at run
  rcases (h.scopes _ _ get).kind with written|⟨n,kind,_⟩
  · simp only [written] at run
    cases Result.ok_injective run
    exact (Costs.same _).more (by decide) (by decide)
  simp only [kind] at run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  obtain ⟨b,_,run⟩ := RustM4.returned run
  cases b with
  | false =>
    cases Result.ok_injective run
    exact (Costs.same _).more (by decide) (by decide)
  | true =>
    obtain ⟨⟨o,_,_⟩,go,run⟩ := RustM4.returned run
    have cost := chase_cost h f ctx at' code cap depth go
    cases o with
    | none => cases Result.ok_injective run; exact cost
    | some _ =>
      obtain ⟨_,_,run⟩ := RustM4.returned run
      cases Result.ok_injective run
      exact cost

theorem algorithm_cost (h : familyChart z block s) (f : Field s.arena st keep here)
    {v a : Validation} {r : Point} (ctx : Contexts v.chains) (at' : here i p)
    (code : Coded v.chains.slots.val r.context (outside s.arena i p))
    (cap : v.chains.slots.val.length ≤ v.clock.storage.val) (depth : p.length ≤ 300)
    {out} (run : admission.validation.Validation.algorithm v s.arena st i r = .ok (out,a)) :
    Costs v.clock a.clock 303 12 := by
  obtain ⟨b,get⟩ := f.stored at'
  obtain ⟨_,w,go,adv,_,_⟩ := charged v.clock (alloc.vec.Vec.len b.arms)
  have start : Costs v.clock w 0 0 := by simpa [(h.scopes _ _ get).arms] using spend go
  rw [admission.validation.Validation.algorithm] at run
  obtain ⟨_,_,run⟩ := RustM4.returned run
  simp only [(Admit.body_iff ..).mpr get,bind_ok,go,uncurry_apply_pair] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := RustM4.returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run; exact start.more (by decide) (by decide)
  obtain ⟨⟨_,_,_⟩,call,run⟩ := RustM4.returned run
  cases Result.ok_injective run
  exact start.thenPay (check_cost h f ctx at' code (cap.trans adv.size) depth call)

end RustM4.HostRules.DottedAdmission
