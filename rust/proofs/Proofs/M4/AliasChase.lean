import Proofs.M4.AliasPath
import Proofs.M4.AliasRest
import Proofs.M4.BodySize
import Proofs.M4.Assoc

/-! Each successful reservation for a new hop buys space for both the
trail and its memo. The remaining machine storage strictly decreases.
An exhausted walk still finishes the inserts on its traversed prefix. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership

/-- Every remembered place is at rest. -/
structure Known (g : graph.Graph) (keep : graph.Instance → Bool)
    (slots : List admission.aliases.Level) (t : scope.Index Unit) (rows : Assoc.Rows Unit) : Prop where
  table : Assoc.Holds t rows
  rests : ∀ r ∈ rows, ∃ p, Coded slots r.1.2 p ∧
    Rests g keep (some ⟨r.1.1,p⟩)

variable {g : graph.Graph} {order : admission.order.Order} {keep : graph.Instance → Bool}
  {here : graph.Instance → Path → Prop} {c d : Chains}
  {p : Path} {i : graph.Instance} {k : Usize} {rows : Assoc.Rows Unit}
  {slots : List admission.aliases.Level}

theorem Known.grow {more : List admission.aliases.Level} {t}
    (h : Known g keep slots t rows) : Known g keep (slots ++ more) t rows := by
  refine ⟨h.table,?_⟩
  intro r mem
  obtain ⟨p,code,rest⟩ := h.rests r mem
  exact ⟨p,code.grow ⟨more,rfl⟩,rest⟩

theorem partner {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : (∀ x ∈ xs, ∃ y ∈ ys, R x y) ∧ ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    constructor
    · intro x mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,List.mem_cons_self,one⟩
      · obtain ⟨y,inside,ok⟩ := ih.1 x mem
        exact ⟨y,List.mem_cons_of_mem _ inside,ok⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨_,List.mem_cons_self,one⟩
      · obtain ⟨x,inside,ok⟩ := ih.2 y mem
        exact ⟨x,List.mem_cons_of_mem _ inside,ok⟩

/-- Locations and the places they stand for. -/
def Pairs (slots : List admission.aliases.Level) (path : List Location) (seen : List Place) : Prop :=
  List.Forall₂ (fun l x => l.id = x.id ∧ Coded slots l.context x.path) path seen.reverse

theorem Pairs.back {path : List Location} {seen : List Place} (h : Pairs slots path seen)
    {l : Location} (mem : l ∈ path) : ∃ y ∈ seen, l.id = y.id ∧ Coded slots l.context y.path := by
  obtain ⟨y,inside,ok⟩ := (partner h).1 l mem
  exact ⟨y,List.mem_reverse.mp inside,ok⟩

theorem Pairs.forth {path : List Location} {seen : List Place} (h : Pairs slots path seen)
    {y : Place} (mem : y ∈ seen) : ∃ l ∈ path, l.id = y.id ∧ Coded slots l.context y.path := by
  obtain ⟨l,inside,ok⟩ := (partner h).2 y (List.mem_reverse.mpr mem)
  exact ⟨l,inside,ok⟩

theorem Pairs.length {path : List Location} {seen : List Place} (h : Pairs slots path seen) :
    path.length = seen.length := by simpa using List.Forall₂.length_eq h

theorem Pairs.grow {path : List Location} {seen : List Place} (h : Pairs slots path seen)
    {more : List admission.aliases.Level} : Pairs (slots ++ more) path seen :=
  List.Forall₂.imp (fun _ _ ok => ⟨ok.1,ok.2.grow ⟨more,rfl⟩⟩) h

theorem inside_outside : inside g keep i (outside g i p) = inside g keep i p := by
  unfold inside outside
  cases rooted g i <;> simp

/-- The last location of the walk holds the newest place. -/
theorem followed {path : alloc.vec.Vec Location} {seen : List Place}
    (pairs : Pairs slots path.val seen) {x} (trail : Trail g keep seen x) {y} (mem : y ∈ seen) :
    ∃ t, admission.aliases.followed g (alloc.vec.Vec.deref path) = .ok (some t) ∧
      latest g seen = some t := by
  cases trail with
  | nil => cases mem
  | @cons y' ys t _ tar _ _ =>
    refine ⟨t,?_,tar⟩
    have pairs' := pairs
    unfold Pairs at pairs'
    rw [List.reverse_cons] at pairs'
    obtain ⟨front,back,last,eq⟩ : ∃ front back,
        List.Forall₂ (fun (l : Location) (x : Place) => l.id = x.id ∧
          Coded slots l.context x.path) back [y'] ∧ path.val = front ++ back :=
      ⟨_,_,List.forall₂_drop_append _ _ _ pairs',(List.take_append_drop _ _).symm⟩
    cases last with
    | @cons l _ rest _ same none' =>
      cases none'
      have len : path.val.length = front.length + 1 := by simp [eq]
      have at' : (core.num.Usize.saturating_sub
          (Slice.len (alloc.vec.Vec.deref path)) 1#usize).val = front.length := by
        simp [RustM3.sub_val,len]
      have read : path.val[front.length]? = some l := by simp [eq]
      obtain ⟨a,stored,kind⟩ : ∃ a, body g y'.id = some a ∧
          ∃ r f, a.kind = .Alias t r f := by
        unfold target at tar
        obtain ⟨a,stored,shape⟩ := Option.bind_eq_some_iff.mp tar
        refine ⟨a,stored,?_⟩
        cases kind : a.kind <;> simp [kind] at shape
        subst shape
        exact ⟨_,_,rfl⟩
      obtain ⟨r,f,kind⟩ := kind
      have fetch' : graph.Graph.body g l.id = .ok a := by
        rw [same.1]
        exact (Admit.body_iff ..).mpr stored
      simp [admission.aliases.followed,lift,fetch,at',read,fetch',kind]

/-- What the chase returns for a chain that starts at `x`. -/
structure Chased (g : graph.Graph) (keep : graph.Instance → Bool)
    (seen : List Place) (path : List Location) (x : Option Place)
    (d : Chains) (path' : List Location) (out : Option graph.Node) : Prop where
  chain : Chain g keep seen (latest g seen) x out
  calm : out = none → Rests g keep x
  trace : out = none → ∀ l ∈ path', l ∈ path ∨
    ∃ p, Coded d.slots.val l.context p ∧ Rests g keep (some ⟨l.id,p⟩)

structure Walked (g : graph.Graph) (keep : graph.Instance → Bool) (c : Chains)
    (seen : List Place) (path : List Location) (x : Option Place) (clock : Meter)
    (rows : Assoc.Rows Unit) (d : Chains) (path' : List Location) (out : Option graph.Node)
    (w : Meter) : Prop where
  contexts : Contexts d
  grows : Grows c d
  bills : Advances clock w
  capacity : d.slots.val.length ≤ w.storage.val
  space : rows.length + path'.length ≤ w.storage.val
  site : ∀ n, out = some n → ∃ e, g.nodes.val[n.val]? = some e
  proved : w.failure = none → Chased g keep seen path x d path' out

private theorem reserve (m : Meter) :
    ∃ cost b w, budget.scale budget.ENTRY 2#usize = .ok cost ∧
      budget.Meter.allocate m cost = .ok (b,w) ∧ Advances m w ∧
      (b = true ↔ w.failure = none) ∧ (b = true → m.storage.val < w.storage.val) := by
  obtain ⟨k,run,eq⟩ := doubled budget.ENTRY (by simp [budget.ENTRY]; scalar_tac)
  obtain ⟨b,w,alloc,adv,iff,extra⟩ := allocated m k
  refine ⟨k,b,w,run,alloc,adv,iff,fun yes => ?_⟩
  rw [extra yes,eq]
  simp [budget.ENTRY]

private theorem halt {tab : scope.Index Unit} {clock : Meter} {path : alloc.vec.Vec Location}
    {out : Option graph.Node} :
    admission.aliases.Chains.chase_loop0 none c g order clock tab path out =
      .ok (c,clock,path,out) := by
  rw [admission.aliases.Chains.chase_loop0.eq_def]

private theorem halted {l : Option Location} {clock : Meter}
    (stored : ∀ location, l = some location → ∃ a, body g location.id = some a)
    (known : Aligned c.known) (bad : clock.failure ≠ none) (order : admission.order.Order)
    (tab : scope.Index Unit) (path : alloc.vec.Vec Location) :
    ∃ w, admission.aliases.Chains.chase_loop0 l c g order clock tab path none =
      .ok (c,w,path,none) ∧ Advances clock w := by
  cases l with
  | none => exact ⟨clock,halt,.refl _⟩
  | some loc =>
    obtain ⟨a,get⟩ := stored loc rfl
    have read : graph.Graph.body g loc.id = .ok a := (Admit.body_iff ..).mpr get
    rw [admission.aliases.Chains.chase_loop0.eq_def]
    simp only [read,bind_ok]
    cases a.kind
    case Alias =>
      obtain ⟨y,look,_⟩ := indexed known loc.id loc.context
      simp only [look,bind_ok]
      cases y with
      | some => exact ⟨clock,by simp [core.option.Option.is_none,halt],.refl _⟩
      | none =>
        obtain ⟨cost,b,w,scale,alloc,adv,iff,_⟩ := reserve clock
        have no : b = false := Bool.eq_false_iff.mpr (mt iff.mp (adv.failed bad))
        exact ⟨w,by simp [core.option.Option.is_none,scale,alloc,no,halt],adv⟩
    all_goals exact ⟨clock,halt,.refl _⟩

theorem chase_loop0 (f : Field g order keep here)
    (ok : Contexts c) (kn : Known g keep c.slots.val c.known rows)
    {x l} (lands : Lands g here c.slots.val x l) {seen : List Place}
    (trail : Trail g keep seen x) (dup : seen.Nodup)
    (posted : ∀ y ∈ seen, ∀ t, target g y.id = some t → ∃ e, g.nodes.val[t.val]? = some e)
    {tab : scope.Index Unit} (good : Aligned tab) {path : alloc.vec.Vec Location}
    (size : tab.entries.val.length = path.val.length)
    (marks : ∀ i k, Entry tab i k () ↔ ∃ l ∈ path.val, l.id = i ∧ l.context = k)
    (pairs : Pairs c.slots.val path.val seen)
    {clock : Meter} (capacity : c.slots.val.length ≤ clock.storage.val)
    (space : rows.length + path.val.length ≤ clock.storage.val) :
    ∃ d w path' out, admission.aliases.Chains.chase_loop0 l c g order clock tab path none =
        .ok (d,w,path',out) ∧ Walked g keep c seen path.val x clock rows d path'.val out w := by
  generalize gap : Usize.max - clock.storage.val = m
  induction m using Nat.strong_induction_on generalizing c x l seen tab path clock with
  | ind m ih =>
    rw [admission.aliases.Chains.chase_loop0.eq_def]
    cases lands with
    | none =>
      exact ⟨c,clock,path,none,rfl,ok,.refl c,.refl _,capacity,space,by simp,
        fun _ => ⟨.left,fun _ => .left,fun _ _ mem => .inl mem⟩⟩
    | @some i p k code at' =>
      obtain ⟨a,stored⟩ := f.stored at'
      have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
      have still : target g i = none →
          Walked g keep c seen path.val (some ⟨i,outside g i p⟩) clock rows c path.val none clock :=
        fun stop => ⟨ok,.refl c,.refl _,capacity,space,by simp,
          fun _ => ⟨.ends stop,fun _ => .ends stop,fun _ _ mem => .inl mem⟩⟩
      simp only [read,bind_ok]
      cases kind : a.kind
      case Alias t r b =>
        have tar : target g i = some t := by simp [target,stored,kind]
        obtain ⟨y,look,exact'⟩ := indexed kn.table.ok i k
        simp only [look,bind_ok]
        cases y with
        | some u =>
          obtain ⟨p',code',rest⟩ :=
            kn.rests _ ((kn.table.reads i k u).mp ((exact' u).mp rfl))
          cases code'.same code
          exact ⟨c,clock,path,none,by simp [core.option.Option.is_none,halt],ok,.refl c,
            .refl _,capacity,space,by simp,
            fun _ => ⟨rest.chain _ _ trail,fun _ => rest,fun _ _ mem => .inl mem⟩⟩
        | none =>
          obtain ⟨cost,paid,w,scale,alloc,adv,iff,extra⟩ := reserve clock
          simp only [core.option.Option.is_none,Option.isNone_none,↓reduceIte,scale,bind_ok,
            alloc,uncurry_apply_pair]
          cases paid
          · exact ⟨c,w,path,none,halt,ok,.refl _,adv,capacity.trans adv.size,
              space.trans adv.size,by simp,fun clean => False.elim (Bool.false_ne_true (iff.mpr clean))⟩
          obtain ⟨_,u,charge,bill,same,_⟩ := charged w 1#usize
          have inc : clock.storage.val < u.storage.val := by rw [same]; exact extra rfl
          have low : path.val.length < Usize.max := by have := storage_bound u; omega
          have moved := adv.trans bill
          simp only [↓reduceIte,charge,bind_ok,uncurry_apply_pair]
          obtain ⟨b,tab',put,good',new,change⟩ := insert good i k () (by rw [size];exact low)
          simp only [put,bind_ok,uncurry_apply_pair]
          have met : (∃ y, Entry tab i k y) ↔ (⟨i,outside g i p⟩ : Place) ∈ seen := by
            constructor
            · rintro ⟨_,hit⟩
              obtain ⟨l,inl,rfl,rfl⟩ := (marks _ _).mp hit
              obtain ⟨y,iny,same,code'⟩ := pairs.back inl
              have : y = ⟨l.id,outside g l.id p⟩ := by
                cases y
                simp only at same code'
                subst same
                rw [code'.same code]
              rwa [this] at iny
            · intro mem
              obtain ⟨l,inl,same,code'⟩ := pairs.forth mem
              exact ⟨(),(marks _ _).mpr ⟨l,inl,same,ok.number code' code⟩⟩
          cases b with
          | false =>
            have mem : (⟨i,outside g i p⟩ : Place) ∈ seen := by
              by_contra absent
              have := new.mpr (mt met.mp absent)
              cases this
            obtain ⟨n,blame,last⟩ := followed (g := g) pairs trail mem
            obtain ⟨y,iny,tar'⟩ : ∃ y ∈ seen, target g y.id = some n := by
              cases seen with
              | nil => cases mem
              | cons y ys => exact ⟨y,List.mem_cons_self,last⟩
            refine ⟨c,u,path,some n,by simp [blame,halt],ok,.refl c,moved,
              capacity.trans moved.size,space.trans moved.size,?_,fun _ => ⟨?_,by simp,by simp⟩⟩
            · intro n' eq
              cases eq
              exact posted y iny _ tar'
            · rw [last]
              exact .back tar mem
          | true =>
            have absent : (⟨i,outside g i p⟩ : Place) ∉ seen := mt met.mpr (new.mp rfl)
            simp only [↓reduceIte] at change ⊢
            obtain ⟨path₁,push,eq⟩ := RustM2.push path ⟨k,i⟩ low
            obtain ⟨r₁,c₁,m₁,q,add,ok₁,grow₁,bill₁,cap₁,code₁,sub,yes⟩ :=
              extend ok f.listing stored code (capacity.trans moved.size)
            rw [inside_outside] at sub yes
            obtain ⟨l₂,c₂,m₂,hop,ok₂,grow₂,bill₂,cap₂,saved,answer⟩ :=
              step f ok₁ at' tar code₁ sub yes cap₁
            have grow := grow₁.trans grow₂
            obtain ⟨more,slots₂⟩ := grow.slots
            have bills := (moved.trans bill₁).trans bill₂
            have rise : clock.storage.val < m₂.storage.val :=
              inc.trans_le (bill₁.size.trans bill₂.size)
            have space₂ : rows.length + path₁.val.length ≤ m₂.storage.val := by
              simp only [eq,List.length_append,List.length_singleton]
              omega
            have kn₂ : Known g keep c₂.slots.val c₂.known rows := by
              rw [grow.known,slots₂]
              exact kn.grow
            simp only [push,bind_ok,add,uncurry_apply_pair,hop]
            by_cases clean : m₂.failure = none
            case neg =>
              obtain ⟨z,run,adv'⟩ := halted saved kn₂.table.ok clean order tab' path₁
              exact ⟨c₂,z,path₁,none,run,ok₂,grow,bills.trans adv',cap₂.trans adv'.size,
                space₂.trans adv'.size,by simp,fun h => False.elim (adv'.failed clean h)⟩
            obtain ⟨x₂,den,land₂⟩ := answer clean
            have den' : Denotes g keep (inside g keep i (outside g i p)) t x₂ := by
              rw [inside_outside]
              exact den
            have pairs₂ : Pairs c₂.slots.val path₁.val (⟨i,outside g i p⟩::seen) := by
              unfold Pairs
              rw [eq,List.reverse_cons,slots₂]
              exact List.rel_append pairs.grow
                (.cons ⟨rfl,code.grow ⟨more,rfl⟩⟩ .nil)
            have post₂ : ∀ y ∈ (⟨i,outside g i p⟩::seen : List Place), ∀ t,
                target g y.id = some t → ∃ e, g.nodes.val[t.val]? = some e := by
              intro y mem t' tar'
              rcases List.mem_cons.mp mem with rfl|older
              · obtain ⟨_,_,_,spine,_⟩ := f.deep at' tar'
                exact spine.start
              · exact posted y older t' tar'
            have less : Usize.max - m₂.storage.val < m := by have := storage_bound m₂; omega
            obtain ⟨d,z,path₂,out,run,res⟩ := ih _ less ok₂ kn₂ land₂ (.cons tar den' trail)
              (List.nodup_cons.mpr ⟨absent,dup⟩) post₂ good'
              (path := path₁) (by simp [change.1,eq,size]) (by
                intro i' k'
                rw [change.2,marks,eq]
                simp only [List.mem_append,List.mem_singleton]
                constructor
                · rintro (⟨l,inl,rfl,rfl⟩|⟨rfl,rfl,_⟩)
                  · exact ⟨l,.inl inl,rfl,rfl⟩
                  · exact ⟨_,.inr rfl,rfl,rfl⟩
                · rintro ⟨l,inl|rfl,rfl,rfl⟩
                  · exact .inl ⟨l,inl,rfl,rfl⟩
                  · exact .inr ⟨rfl,rfl,trivial⟩) pairs₂ cap₂ space₂ rfl
            refine ⟨d,z,path₂,out,run,res.contexts,grow.trans res.grows,bills.trans res.bills,
              res.capacity,res.space,res.site,fun good => ?_⟩
            have proof := res.proved good
            refine ⟨?_,?_,?_⟩
            · have chain := proof.chain
              simp only [latest,tar] at chain
              exact .hop tar absent den' chain
            · intro calm
              exact .hop tar den' (proof.calm calm)
            · intro calm l mem
              rcases proof.trace calm l mem with old|new
              · rw [eq] at old
                rcases List.mem_append.mp old with older|last
                · exact .inl older
                · cases List.mem_singleton.mp last
                  refine .inr ⟨outside g i p,?_,.hop tar den' (proof.calm calm)⟩
                  exact (code.grow ⟨more,slots₂⟩).grow res.grows.slots
              · exact .inr new
      all_goals
        have stop : target g i = none := by simp [target,stored,kind]
        exact ⟨c,clock,path,none,halt,still stop⟩

theorem chase_loop1 {ls : List Location} {it} (tail : Rest it ls) (ok : Contexts c)
    {clock : Meter} (space : rows.length + ls.length ≤ clock.storage.val)
    (table : Assoc.Holds c.known rows)
    (kn : clock.failure = none → Known g keep c.slots.val c.known rows)
    (calm : clock.failure = none → ∀ l ∈ ls, ∃ p, Coded c.slots.val l.context p ∧
      Rests g keep (some ⟨l.id,p⟩)) :
    ∃ d rows', admission.aliases.Chains.chase_loop1 it c = .ok d ∧ Contexts d ∧
      d.slots = c.slots ∧ rows'.length ≤ clock.storage.val ∧
      (clock.failure = none → Known g keep d.slots.val d.known rows') := by
  induction ls generalizing it c rows with
  | nil =>
    exact ⟨c,rows,by rw [admission.aliases.Chains.chase_loop1,exhausted tail,bind_ok];rfl,
      ok,rfl,by simpa using space,kn⟩
  | cons l ls ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have := storage_bound clock
    simp only [List.length_cons] at space
    obtain ⟨t,put,held⟩ := table.put l.id l.context () (by omega)
    let rs := if (Assoc.find rows l.id l.context).isNone then rows ++ [((l.id,l.context),())]
      else rows
    have small : rs.length + ls.length ≤ clock.storage.val := by
      unfold rs
      split
      · simp only [List.length_append,List.length_singleton]
        omega
      · omega
    have next : clock.failure = none → Known g keep c.slots.val t rs := by
      intro clean
      refine ⟨held,?_⟩
      intro r mem
      unfold rs at mem
      split at mem
      · rcases List.mem_append.mp mem with old|last
        · exact (kn clean).rests r old
        · cases List.mem_singleton.mp last
          exact calm clean l List.mem_cons_self
      · exact (kn clean).rests r mem
    obtain ⟨d,rows',run,done,same,room,final⟩ := ih (c := {c with known := t}) rest
      ⟨ok.ok,ok.size,ok.link⟩ small held next (fun h l mem => calm h l (List.mem_cons_of_mem _ mem))
    exact ⟨d,rows',by
      rw [admission.aliases.Chains.chase_loop1,get,bind_ok,uncurry_apply_pair]
      simp only [put,bind_ok,uncurry_apply_pair,run],done,same,room,final⟩

theorem chase (f : Field g order keep here)
    (ok : Contexts c) (kn : Known g keep c.slots.val c.known rows) (at' : here i p)
    (code : Coded c.slots.val k (outside g i p)) {clock : Meter}
    (cap : c.slots.val.length ≤ clock.storage.val) (room : rows.length ≤ clock.storage.val) :
    ∃ out d w rows', admission.aliases.Chains.chase c g order k i clock = .ok (out,d,w) ∧
      Contexts d ∧ (∃ more, d.slots.val = c.slots.val ++ more) ∧ Advances clock w ∧
      d.slots.val.length ≤ w.storage.val ∧ rows'.length ≤ w.storage.val ∧
      (w.failure = none → Known g keep d.slots.val d.known rows' ∧
        Chain g keep [] none (some ⟨i,outside g i p⟩) out) ∧
      ∀ n, out = some n → ∃ e, g.nodes.val[n.val]? = some e := by
  obtain ⟨tab,make,good,len,none'⟩ := empty Unit
  obtain ⟨d,w,path,out,run,res⟩ := chase_loop0 f ok kn (.some code at') (seen := []) .nil
    .nil (by simp) good (path := alloc.vec.Vec.new Location) (by simp [len])
    (by
      intro i k
      constructor
      · intro hit
        exact nomatch (none' i k ()).mpr hit
      · rintro ⟨_,mem,_⟩
        simp at mem) (by simp [Pairs]) cap (by simpa using room)
  obtain ⟨more,slots'⟩ := res.grows.slots
  have kn' : Known g keep d.slots.val d.known rows := by
    rw [res.grows.known,slots']
    exact kn.grow
  have start : admission.aliases.Chains.chase_loop0
      (some {context := k, id := i}) c g order clock tab (alloc.vec.Vec.new Location) none =
        .ok (d,w,path,out) := run
  cases out with
  | some n =>
    refine ⟨some n,d,w,rows,?_,res.contexts,res.grows.slots,res.bills,res.capacity,
      room.trans res.bills.size,fun clean => ⟨kn',(res.proved clean).chain⟩,res.site⟩
    simp only [admission.aliases.Chains.chase,make,bind_ok,start]
    simp [core.option.Option.is_none]
  | none =>
    have rest := rest_start (alloc.vec.Vec.deref path)
    rw [deref_val] at rest
    obtain ⟨d',rows',run',done,same,fit,final⟩ :=
      chase_loop1 rest res.contexts res.space kn'.table (fun _ => kn') (by
        intro clean l mem
        rcases (res.proved clean).trace rfl l mem with old|new
        · simp at old
        · exact new)
    refine ⟨none,d',w,rows',?_,done,⟨more,by rw [same,slots']⟩,res.bills,
      by rw [same]; exact res.capacity,fit,fun clean => ⟨final clean,(res.proved clean).chain⟩,by simp⟩
    simp only [admission.aliases.Chains.chase,make,bind_ok,start]
    simp [core.option.Option.is_none,core.slice.Slice.iter,run']

end RustM4.HostRules
