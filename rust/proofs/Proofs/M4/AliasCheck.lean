import Proofs.M4.AliasChase
import Relations.M4.HostContexts

/-! The check of one algorithm as an alias, and the contexts that supplied
parents give to what they declare. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership

variable {g : graph.Graph} {order : admission.order.Order} {keep : graph.Instance → Bool}
  {here : graph.Instance → Path → Prop} {c : Chains}
  {p : Path} {i : graph.Instance} {k : Usize} {rows : Assoc.Rows Unit}

/-- The shape is judged first, then the chain. -/
structure Checked (g : graph.Graph) (keep : graph.Instance → Bool) (c : Chains)
    (i : graph.Instance) (p : Path) (m : Meter) (out : Option admission.Verdict)
    (d : Chains) (w : Meter) (rows : Assoc.Rows Unit) : Prop where
  contexts : Contexts d
  slots : ∃ more, d.slots.val = c.slots.val ++ more
  bills : Advances m w
  capacity : d.slots.val.length ≤ w.storage.val
  space : rows.length ≤ w.storage.val
  proved : w.failure = none → Known g keep d.slots.val d.known rows ∧
    (target g i = none → out = none) ∧ (target g i ≠ none → ∀ n, Breaks g keep i p n out)

theorem check (f : Field g order keep here)
    (ok : Contexts c) (kn : Known g keep c.slots.val c.known rows) (at' : here i p)
    (code : Coded c.slots.val k (outside g i p)) {clock : Meter}
    (cap : c.slots.val.length ≤ clock.storage.val) (room : rows.length ≤ clock.storage.val) :
    ∃ out d w rows', admission.aliases.Chains.check c g order k i clock = .ok (out,d,w) ∧
      Checked g keep c i p clock out d w rows' := by
  obtain ⟨a,stored⟩ := f.stored at'
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  have other (stop : target g i = none)
      (run : admission.aliases.Chains.check c g order k i clock = .ok (none,c,clock)) :
      ∃ out d w rows', admission.aliases.Chains.check c g order k i clock = .ok (out,d,w) ∧
        Checked g keep c i p clock out d w rows' :=
    ⟨none,c,clock,rows,run,ok,⟨[],by simp⟩,.refl _,cap,room,
      fun _ => ⟨kn,fun _ => rfl,fun no => (no stop).elim⟩⟩
  cases kind : a.kind
  case Alias t r b =>
    have tar : target g i = some t := by simp [target,stored,kind]
    obtain ⟨_,_,_,path,_,_⟩ := f.deep at' tar
    obtain ⟨e,get⟩ := path.start
    have node := (Admit.expr_iff ..).mpr get
    cases shape : shaped e.term with
    | false =>
      refine ⟨some (refuse (.InvalidAlias t) e.site),c,clock,rows,?_,ok,⟨[],by simp⟩,
        .refl _,cap,room,fun _ => ⟨kn,
        (fun no => nomatch tar.symm.trans no),fun _ n => .shape tar get shape⟩⟩
      rw [admission.aliases.Chains.check,read,bind_ok]
      simp only [kind,node,bind_ok]
      cases term : e.term with
      | Read _ | Parameter _ => simp [shaped,term] at shape
      | Dot _ _ _ args _ =>
        cases args with
        | none => simp [shaped,term] at shape
        | some _ => simp [refuse]
      | _ => simp [refuse]
    | true =>
      obtain ⟨out,d,w,rows',go,done,more,adv,cap',room',proof,site⟩ :=
        chase f ok kn at' code cap room
      refine ⟨out.map fun n => refuse (.AliasCycle n) (siteOf g n),d,w,rows',?_,done,more,adv,
        cap',room',fun h => ⟨(proof h).1,(fun no => nomatch tar.symm.trans no),
        fun _ n => .chain tar get shape (proof h).2⟩⟩
      rw [admission.aliases.Chains.check,read,bind_ok]
      simp only [kind,node,bind_ok]
      have finish : Aeneas.Std.bind (admission.aliases.Chains.chase c g order k i clock)
          (uncurry fun o => uncurry fun next bill => match o with
            | none => .ok (none,next,bill)
            | some n => Aeneas.Std.bind (graph.Graph.expr g n) fun e' =>
              .ok (some (.Refused ⟨.AliasCycle n,e'.site⟩),next,bill)) =
          .ok (out.map fun n => refuse (.AliasCycle n) (siteOf g n),d,w) := by
        rw [go,bind_ok,uncurry_apply_pair,uncurry_apply_pair]
        cases out with
        | none => rfl
        | some n =>
          obtain ⟨e',get'⟩ := site n rfl
          simp [(Admit.expr_iff ..).mpr get',siteOf,get',refuse]
      cases term : e.term with
      | Read _ | Parameter _ =>
        simp only [bind_ok,↓reduceIte]
        exact finish
      | Dot _ _ _ args _ =>
        cases args with
        | none =>
          simp only [bind_ok,↓reduceIte]
          exact finish
        | some _ => simp [shaped,term] at shape
      | _ => simp [shaped,term] at shape
  all_goals
    refine other (by simp [target,stored,kind]) ?_
    rw [admission.aliases.Chains.check,read,bind_ok]
    simp only [kind]

theorem Climb.around {q : Option graph.Parent} {vs : List graph.Instance} (h : Climb g q vs) :
    Around g keep q (vs.foldr (inside g keep) []) := by
  induction h with
  | root => exact .root
  | level get stored _ ih => exact .level get stored ih

theorem climb_up {q : Option graph.Parent} {vs xs : List graph.Instance} (h : Climb g q vs)
    {s : walk.Pending graph.Instance} (stack : Stack s xs)
    (room : vs.length + xs.length ≤ Usize.max) :
    ∃ r, admission.aliases.Chains.host_loop0 q g s = .ok r ∧ Stack r (vs.reverse ++ xs) := by
  induction h generalizing s xs with
  | root =>
    exact ⟨s,by rw [admission.aliases.Chains.host_loop0],by simpa using stack⟩
  | @level q v a vs get stored _ ih =>
    simp only [List.length_cons] at room
    obtain ⟨u,push,top⟩ := Stack.push stack v.view (by omega)
    obtain ⟨r,run,all⟩ := ih top (by simp only [List.length_cons];omega)
    refine ⟨r,?_,by simpa using all⟩
    have level : graph.Graph.level g q = .ok v := by simp [graph.Graph.level,fetch,get]
    rw [admission.aliases.Chains.host_loop0]
    simp only [level,push,(Admit.body_iff ..).mpr stored,bind_ok,run]

/-- Every tail of a climb belongs to a parent further up. -/
theorem Climb.tails {q : Option graph.Parent} {vs : List graph.Instance} (h : Climb g q vs)
    {P : graph.Parent → Prop} (start : ∀ x, q = some x → P x)
    (up : ∀ x v a y, P x → g.levels.val[x.val]? = some v → body g v.view = some a →
      a.parent = some y → P y) :
    ∀ xs, xs <:+ vs → xs ≠ [] → ∃ x, P x ∧ Climb g (some x) xs := by
  induction h with
  | root =>
    intro xs tail full
    exact (full (List.suffix_nil.mp tail)).elim
  | @level q v a vs get stored above ih =>
    intro xs tail full
    rcases List.suffix_cons_iff.mp tail with rfl|inner
    · exact ⟨q,start q rfl,.level get stored above⟩
    · exact ih (fun x eq => up q v a x (start q rfl) get stored eq) xs inner full

theorem climb_down (marks : Listing order keep)
    {vs : List graph.Instance} (stored : ∀ i ∈ vs, ∃ a, body g i = some a)
    {s : walk.Pending graph.Instance} (stack : Stack s vs) (ok : Contexts c)
    (code : Coded c.slots.val k p) {clock : Meter}
    (cap : c.slots.val.length ≤ clock.storage.val) :
    ∃ r d w, admission.aliases.Chains.host_loop1 s c g order clock k = .ok (r,d,w) ∧
      Contexts d ∧ Grows c d ∧ Advances clock w ∧ d.slots.val.length ≤ w.storage.val ∧
      (w.failure = none → Coded d.slots.val r (vs.reverse.foldr (inside g keep) p)) := by
  induction vs generalizing p s c k clock with
  | nil =>
    refine ⟨k,c,clock,?_,ok,.refl c,.refl _,cap,fun _ => by simpa using code⟩
    rw [admission.aliases.Chains.host_loop1,Stack.nil stack,bind_ok]
    rfl
  | cons v vs ih =>
    obtain ⟨u,pop,rest⟩ := Stack.pop stack
    obtain ⟨a,get⟩ := stored v List.mem_cons_self
    obtain ⟨_,m,bill,adv,_,_⟩ := charged clock 1#usize
    obtain ⟨k',c',m',q,add,ok',grow,adv',cap',code',_,same⟩ :=
      extend ok marks get code (cap.trans adv.size)
    obtain ⟨r,d,w,run,done,grow',bills,space,out⟩ :=
      ih (fun i m => stored i (List.mem_cons_of_mem _ m)) rest ok' code' cap'
    refine ⟨r,d,w,?_,done,grow.trans grow',(adv.trans adv').trans bills,space,?_⟩
    · rw [admission.aliases.Chains.host_loop1,pop,bind_ok,uncurry_apply_pair]
      simp only [bill,bind_ok,uncurry_apply_pair,add,run]
    intro clean
    simpa [same (bills.clean clean)] using out clean

theorem Climb.stored {q : Option graph.Parent} {vs : List graph.Instance} (h : Climb g q vs) :
    ∀ i ∈ vs, ∃ a, body g i = some a := by
  induction h with
  | root => simp
  | level _ stored _ ih =>
    intro i mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,stored⟩
    · exact ih i mem

/-- A supplied parent gives the context of its whole chain of parents. -/
theorem host (marks : Listing order keep) {q : graph.Parent}
    {vs : List graph.Instance} (h : Climb g (some q) vs) (short : vs.length ≤ Usize.max)
    (ok : Contexts c) {clock : Meter} (cap : c.slots.val.length ≤ clock.storage.val) :
    ∃ r d w, admission.aliases.Chains.host c g order q clock = .ok (r,d,w) ∧
      Contexts d ∧ Grows c d ∧ Advances clock w ∧ d.slots.val.length ≤ w.storage.val ∧
      (w.failure = none → Coded d.slots.val r (vs.foldr (inside g keep) [])) := by
  obtain ⟨s,make,blank⟩ := Stack.fresh graph.Instance
  obtain ⟨u,up,all⟩ := climb_up h blank (by simpa using short)
  rw [List.append_nil] at all
  obtain ⟨r,d,w,run,done,grow,adv,space,out⟩ := climb_down marks
    (fun i m => h.stored i (List.mem_reverse.mp m)) all ok .nil cap
  refine ⟨r,d,w,?_,done,grow,adv,space,by simpa using out⟩
  simp only [admission.aliases.Chains.host,make,bind_ok,up,run]

end RustM4.HostRules
