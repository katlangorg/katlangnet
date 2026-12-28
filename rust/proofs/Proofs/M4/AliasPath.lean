import Proofs.M4.AliasContext
import Proofs.M4.MemberTable
import Proofs.M4.Stack

/-! One step of an alias chain. A name is looked up in the bodies around
the target. A member path walks down from its head, and every member is
declared in the context of the body before it. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership

abbrev Location := admission.aliases.Location

/-- What a chain may rely on. `here i p` says that body `i` is declared or
written in context `p`. -/
structure Field (g : graph.Graph) (order : admission.order.Order) (keep : graph.Instance → Bool)
    (here : graph.Instance → Path → Prop) : Prop where
  listing : Listing order keep
  table : Aligned order.members
  stored : ∀ {i p}, here i p → ∃ a, body g i = some a
  names : ∀ {i p}, here i p → Declares g order.members i
  around : ∀ {i p j q}, here i p → (j::q) <:+ inside g keep i p →
    Declares g order.members j ∧ ∀ n k, declared g j n = some k → here k (j::q)
  member : ∀ {i p n k}, here i p → declared g i n = some k → here k (inside g keep i p)
  block : ∀ {i p t h ns e j}, here i p → target g i = some t → Spine g t h ns →
    g.nodes.val[h.val]? = some e → e.term = .Block j → here j (inside g keep i p)
  deep : ∀ {i p t}, here i p → target g i = some t →
    ∃ h ns e, Spine g t h ns ∧ g.nodes.val[h.val]? = some e ∧ ns.length < Usize.max

/-- The selected body remains well formed even when an allocation
stopped the walk. Its context is observable only while the meter is clear. -/
inductive Reads (here : graph.Instance → Path → Prop) (xs : List admission.aliases.Level)
    (m : Meter) : Option Place → Option Location → Prop where
  | none : Reads here xs m none none
  | some {i p k q} : Coded xs k q → (m.failure = none → q = p) → here i p →
      Reads here xs m (some ⟨i,p⟩) (some ⟨k,i⟩)

variable {g : graph.Graph} {order : admission.order.Order} {keep : graph.Instance → Bool}
  {here : graph.Instance → Path → Prop} {c : Chains} {p : Path}
  {i : graph.Instance} {k : Usize} {t h : graph.Node} {ns : List graph.Name}

theorem lexical_loop (f : Field g order keep here) (at' : here i p) (n : graph.Name)
    {q : Path} (tail : q <:+ inside g keep i p) (code : Coded c.slots.val k q) (m : Meter) :
    ∃ r t, admission.aliases.Chains.lexical_loop c g order n m k none = .ok (r,t) ∧
      Advances m t ∧ Reads here c.slots.val t (lexical g n q) r := by
  induction q generalizing k m with
  | nil =>
    cases code
    refine ⟨none,m,?_,.refl m,.none⟩
    rw [admission.aliases.Chains.lexical_loop]
    simp
  | cons j q ih =>
    have whole := code
    cases code with
    | @cons _ up _ _ s slot num rest =>
      have nz : (k != 0#usize) = true := by
        rw [bne_iff_ne]
        intro zero
        simp [zero] at num
      have low : (core.num.Usize.saturating_sub k 1#usize).val = s := by
        simp [RustM3.sub_val,num]
      obtain ⟨known,next⟩ := f.around at' tail
      obtain ⟨r,look,exact'⟩ := indexed f.table j n
      have sub : q <:+ inside g keep i p := (List.suffix_cons j q).trans tail
      rw [admission.aliases.Chains.lexical_loop]
      obtain ⟨_,clock,bill,adv,_,_⟩ := charged m 1#usize
      simp only [nz,↓reduceIte,lift,bind_ok,fetch,deref_val,low,slot,bill,look,uncurry_apply_pair]
      rcases known n r exact' with ⟨rfl,miss⟩|⟨memberId,v,rfl,get,decl⟩
      · obtain ⟨out,t,run,after,ok⟩ := ih sub rest clock
        exact ⟨out,t,run,adv.trans after,by simpa [lexical,miss] using ok⟩
      · have read : graph.Graph.property g memberId = .ok v := (Admit.property_iff ..).mpr get
        refine ⟨some ⟨k,v.body⟩,clock,?_,adv,?_⟩
        · simp only [read,bind_ok]
          rw [admission.aliases.Chains.lexical_loop]
          simp
        · simpa [lexical,decl] using Reads.some (m := clock) whole (fun _ => rfl) (next _ _ decl)

/-- The names of a member path come off the stack from the head outwards. -/
theorem climb (path : Spine g t h ns) {s : walk.Pending graph.Name} {xs : List graph.Name}
    (stack : Stack s xs) (room : ns.length + xs.length < Usize.max) (clock : Meter) :
    ∃ m r, admission.aliases.Chains.step_loop0 g clock s t = .ok (m,r,h) ∧
      Advances clock m ∧ Stack r (ns ++ xs) := by
  induction path generalizing s xs clock with
  | @head n e get stop =>
    refine ⟨clock,s,?_,.refl clock,by simpa using stack⟩
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok]
    cases shape : e.term <;> try rfl
    rename_i r m a args b
    cases args with
    | none => exact (stop _ _ _ _ shape).elim
    | some _ => rfl
  | @dot n e r m a b h ns get shape _ ih =>
    simp only [List.length_append,List.length_singleton] at room
    obtain ⟨u,push,top⟩ := Stack.push stack m (by omega)
    obtain ⟨_,w,charge,adv,_,_⟩ := charged clock 1#usize
    obtain ⟨next,v,run,paid,all⟩ := ih top (by simp only [List.length_cons];omega) w
    refine ⟨next,v,?_,adv.trans paid,by simpa using all⟩
    rw [admission.aliases.Chains.step_loop0,(Admit.expr_iff ..).mpr get,bind_ok]
    simp [shape,charge,push,run]

theorem descend (f : Field g order keep here) {s : walk.Pending graph.Name}
    (stack : Stack s ns) {c : Chains} (ok : Contexts c) {x l} {m : Meter}
    (start : Reads here c.slots.val m x l) (room : c.slots.val.length ≤ m.storage.val) :
    ∃ d t r, admission.aliases.Chains.step_loop1 s c g order m l = .ok (d,t,r) ∧ Contexts d ∧
      Grows c d ∧ Advances m t ∧ d.slots.val.length ≤ t.storage.val ∧
      Reads here d.slots.val t (x.bind (follow g keep ns)) r := by
  induction ns generalizing s c x l m with
  | nil =>
    refine ⟨c,m,l,?_,ok,.refl c,.refl m,room,?_⟩
    · rw [admission.aliases.Chains.step_loop1,Stack.nil stack,bind_ok]
      rfl
    · cases start with
      | none => exact .none
      | some code eq at' => exact .some code eq at'
  | cons n ns ih =>
    obtain ⟨u,pop,rest⟩ := Stack.pop stack
    rw [admission.aliases.Chains.step_loop1,pop,bind_ok,uncurry_apply_pair]
    cases start with
    | none =>
      obtain ⟨d,t,r,run,ok',grow,paid,free,out⟩ := ih rest ok .none room
      exact ⟨d,t,r,run,ok',grow,paid,free,by simpa using out⟩
    | @some i p k q code eq at' =>
      obtain ⟨r,look,exact'⟩ := indexed f.table i n
      simp only [look,bind_ok]
      rcases f.names at' n r exact' with ⟨rfl,miss⟩|⟨a,v,rfl,get,decl⟩
      · obtain ⟨d,t,r,run,ok',grow,paid,free,out⟩ := ih rest ok .none room
        exact ⟨d,t,r,run,ok',grow,paid,free,by simpa [follow,member,miss] using out⟩
      · obtain ⟨b,stored⟩ := f.stored at'
        obtain ⟨k',c',m',q',add,ok',grow',bill,room',code',_,actual⟩ :=
          extend ok f.listing stored code room
        have right : m'.failure = none → q' = inside g keep i p := by
          intro clear
          rw [actual clear,eq (bill.clean clear)]
        obtain ⟨d,t,r,run,done,grow,paid,free,out⟩ :=
          ih rest ok' (.some code' right (f.member at' decl)) room'
        refine ⟨d,t,r,?_,done,grow'.trans grow,bill.trans paid,free,?_⟩
        · simp only [add,bind_ok,uncurry_apply_pair,(Admit.property_iff ..).mpr get,run]
        simpa [follow,member,decl] using out

/-- A block is the head of a longer path exactly if it is not the target
itself, because the two nodes hold different terms. -/
theorem Spine.apart (path : Spine g t h ns) {e : graph.Expression} {j : graph.Instance}
    (get : g.nodes.val[h.val]? = some e) (block : e.term = .Block j) :
    (h != t) = !ns.isEmpty := by
  cases path with
  | head _ _ => simp
  | dot get' shape _ =>
    have ne : h ≠ t := by
      intro eq
      subst eq
      rw [get] at get'
      cases get'
      rw [block] at shape
      cases shape
    simp [ne]

/-- The result of a step stands in its own context, which a module empties. -/
inductive Lands (g : graph.Graph) (here : graph.Instance → Path → Prop)
    (xs : List admission.aliases.Level) : Option Place → Option Location → Prop where
  | none : Lands g here xs none none
  | some {i : graph.Instance} {p : Path} {k : Usize} :
      Coded xs k (outside g i p) → here i p →
      Lands g here xs (some ⟨i,outside g i p⟩) (some ⟨k,i⟩)

theorem step (f : Field g order keep here) (ok : Contexts c) (at' : here i p)
    (tar : target g i = some t) {q : Path} (code : Coded c.slots.val k q)
    (sub : q <:+ inside g keep i p) {clock : Meter}
    (exactAt : clock.failure = none → q = inside g keep i p)
    (room : c.slots.val.length ≤ clock.storage.val) :
    ∃ r d w, admission.aliases.Chains.step c g order k t clock = .ok (r,d,w) ∧ Contexts d ∧
      Grows c d ∧ Advances clock w ∧ d.slots.val.length ≤ w.storage.val ∧
      (∀ loc, r = some loc → ∃ a, body g loc.id = some a) ∧
      (w.failure = none → ∃ x, Denotes g keep (inside g keep i p) t x ∧ Lands g here d.slots.val x r) := by
  obtain ⟨h,ns,e,path,get,short⟩ := f.deep at' tar
  obtain ⟨s,make,blank⟩ := Stack.fresh graph.Name
  obtain ⟨m,s',up,spent,names⟩ := climb path blank (by simpa using short) clock
  rw [List.append_nil] at names
  have read := (Admit.expr_iff ..).mpr get
  have first : ∃ l w x, (match e.term with
      | graph.Term.Read titleAt => Aeneas.Std.bind
          (admission.aliases.Chains.lexical c g order k titleAt m) fun pair => .ok (pair.2,pair.1)
      | graph.Term.Block id => Aeneas.Std.bind
          (if (h != t) = true then .ok (some (⟨k,id⟩ : Location)) else .ok none) fun o => .ok (m,o)
      | _ => .ok (m,none) : Result _) = .ok (w,l) ∧ Advances m w ∧
        Reads here c.slots.val w x l ∧
        (w.failure = none → x = origin g e.term ns.isEmpty (inside g keep i p)) := by
    cases shape : e.term
    case Read n =>
      obtain ⟨r,w,run,paid,hit⟩ := lexical_loop f at' n sub code m
      refine ⟨r,w,_,by simp [admission.aliases.Chains.lexical,run],paid,hit,?_⟩
      intro clean
      rw [exactAt (spent.clean (paid.clean clean))]
      rfl
    case Block j =>
      have side := path.apart get shape
      simp only [side,origin]
      cases ns.isEmpty with
      | true => exact ⟨none,m,none,by simp,.refl m,.none,fun _ => rfl⟩
      | false =>
        exact ⟨_,m,_,by simp,.refl m,.some code (fun h => exactAt (spent.clean h))
          (f.block at' tar path get shape),fun _ => rfl⟩
    all_goals exact ⟨none,m,none,rfl,.refl m,.none,fun _ => rfl⟩
  obtain ⟨l,w,x,start,paid,fromHead,headAt⟩ := first
  obtain ⟨d,w',r,down,done,grow,advance,fits,out⟩ := descend f names ok fromHead
    (room.trans (spent.size.trans paid.size))
  have bills := (spent.trans paid).trans advance
  have run : admission.aliases.Chains.step c g order k t clock = (do
      match (generalizing := false) r with
      | none => .ok (none,d,w')
      | some value =>
        let a ← graph.Graph.body g value.id
        if core.option.Option.is_some a.module then .ok (some {value with context := 0#usize},d,w')
        else .ok (r,d,w')) := by
    rw [admission.aliases.Chains.step,make,bind_ok,up,bind_ok,uncurry_apply_pair]
    simp only [uncurry_apply_pair,read,bind_ok]
    have eq : ∀ {α β : Type} {x y : Result α} (f : α → Result β), x = y →
        Aeneas.Std.bind x f = Aeneas.Std.bind y f := by
      intro _ _ _ _ _ same
      rw [same]
    refine (eq _ (y := .ok (w,l)) ?_).trans ?_
    · rw [←start]
      cases e.term <;> rfl
    · simp only [bind_ok,uncurry_apply_pair,down]
      cases r <;> rfl
  have goal (clean : w'.failure = none) :
      Denotes g keep (inside g keep i p) t ((x.bind (follow g keep ns)).map
        fun z => ⟨z.id,outside g z.id z.path⟩) := by
    rw [headAt (advance.clean clean)]
    exact .path path get
  generalize x.bind (follow g keep ns) = y at out goal
  cases out with
  | none => exact ⟨none,d,w',by rw [run],done,grow,bills,fits,by simp,
      fun clear => ⟨_,goal clear,.none⟩⟩
  | @some i' p' k' q' code' sameAt at'' =>
    obtain ⟨a,stored⟩ := f.stored at''
    have body' : graph.Graph.body g i' = .ok a := (Admit.body_iff ..).mpr stored
    have flag : rooted g i' = a.module.isSome := by simp [rooted,stored]
    cases shape : a.module with
    | none =>
      have same : outside g i' p' = p' := by simp [outside,flag,shape]
      refine ⟨some ⟨k',i'⟩,d,w',?_,done,grow,bills,fits,?_,?_⟩
      · rw [run];simp [body',shape,core.option.Option.is_some]
      · rintro _ eq;cases eq;exact ⟨a,stored⟩
      · intro clear
        exact ⟨_,goal clear,.some (by rw [same,←sameAt clear];exact code') at''⟩
    | some _ =>
      have same : outside g i' p' = [] := by simp [outside,flag,shape]
      refine ⟨some ⟨0#usize,i'⟩,d,w',?_,done,grow,bills,fits,?_,?_⟩
      · rw [run];simp [body',shape,core.option.Option.is_some]
      · rintro _ eq;cases eq;exact ⟨a,stored⟩
      · exact fun clear => ⟨_,goal clear,.some (by rw [same];exact .nil) at''⟩

end RustM4.HostRules
