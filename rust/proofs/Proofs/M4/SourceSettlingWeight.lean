import Proofs.M4.SourceSettlingPlacing
import Proofs.M4.SourceCopyPrice
import Proofs.M4.SourceScheduledRewritingHoused
import Proofs.M4.SourceReachedSettlementLedger

/-! What the written rows cost when detection copies them. Every written row of
every level belongs to one output slot, and every part has one holder, so the
rows of all levels together cost at most four nodes for each stored node. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel Ownership
open SourceImage.Discovery (Job target)
open Access.Placement (Holder Hoisting)
open SourceImage.PropertyOwners (Listed Distinct)

/-- Nodes that detection may build for one expression. A dotted one may become a call with a
spread receiver. -/
def cost : graph.Term → Nat
  | .Dot .. => 2
  | _ => 1

/-- A loaded expression with the price of everything below it. -/
inductive Paid (g : graph.Graph) : Nat → graph.Node → Prop
  | intro {n e es w k} (read : g.nodes.val[n.val]? = some e)
      (parts : children g e.term = some es) (below : ∀ x ∈ es, Paid g (w x) x.1)
      (size : cost e.term + (es.map w).sum ≤ k) : Paid g k n

variable {g : graph.Graph} {s : scope.Scopes}
  {bodies : graph.Instance → Prop} {nodes side : graph.Node → Prop}
  {up : graph.Node → Option Job} {write : graph.Instance → Option graph.Member}
  {i o : graph.Instance} {n : graph.Node}

private theorem positioned {o : graph.Instance} {k : Nat} {xs : List graph.Node}
    {rs : List scope.Row} (rows : Consecutive o k xs rs) : rs.map (·.value) = xs := by
  induction rows with
  | endAt => rfl
  | next _ ih => simp [ih]

/-- The rows that members write belong to their holders, and the other rows to the body. -/
private structure Woke (g : graph.Graph) (up : graph.Node → Option Job) (ns : List graph.Node)
    (ms : List graph.Member) (i j : Nat) (rs : List scope.Row) : Prop where
  grow : i ≤ j
  once : (rs.map (·.value)).Nodup
  each : ∀ r ∈ rs, (r.value ∈ ns.drop i ∧ r.value ∉ ns.drop j) ∨ ∃ m ∈ ms, ∃ p,
    g.members.val[m.val]? = some p ∧ Holder g p.body.val ∧ up r.value = some (.body p.body)

private theorem weave (part : Sole g bodies nodes side up write) {ns : List graph.Node}
    (own : ∀ x ∈ ns, up x = some (.body o)) (once : ns.Nodup) (lone : ¬Holder g o.val)
    {ms i j rs} (rows : Woven g o ns ms i j rs) (distinct : ms.Nodup)
    (all : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body ∧
      (Holder g p.body.val → write p.body = some m)) : Woke g up ns ms i j rs := by
  induction rows with
  | nil => exact ⟨le_rfl,by simp,by simp⟩
  | skip _ _ _ _ ih =>
    have prior := ih (List.nodup_cons.mp distinct).2 fun m hit => all m (List.mem_cons_of_mem _ hit)
    refine ⟨prior.grow,prior.once,fun r hit => (prior.each r hit).imp id ?_⟩
    rintro ⟨m,mem,rest⟩
    exact ⟨m,List.mem_cons_of_mem _ mem,rest⟩
  | @holder m p a ms i j rows n front rhs member body assigned stored piece _ ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp distinct
    have prior := ih distinct fun m hit => all m (List.mem_cons_of_mem _ hit)
    obtain ⟨q,again,inside,writes⟩ := all m List.mem_cons_self
    cases Option.some.inj (member.symm.trans again)
    have held : Holder g p.body.val := by
      unfold beforeAssignment at assigned
      split at assigned
      · next k eq => exact ⟨k,by rw [body]; exact eq⟩
      cases assigned
    have mine := writes held
    obtain ⟨b,read,stead⟩ := part.body _ inside
    cases Option.some.inj (body.symm.trans read)
    obtain ⟨v,at_,single,outs⟩ := stead.output
    obtain ⟨w,also,rfl⟩ := stored
    cases Option.some.inj (at_.symm.trans also)
    have next : i ≤ max i (min n.val ns.length) := le_max_left _ _
    have cut : ns.drop i = (ns.drop i).take (n.val-i) ++ ns.drop (max i (min n.val ns.length)) := by
      rcases le_total n.val i with low | high
      · rw [Nat.sub_eq_zero_of_le low,List.take_zero,List.nil_append]
        congr 1
        omega
      by_cases far : n.val ≤ ns.length
      · rw [show max i (min n.val ns.length) = i + (n.val - i) by omega,← List.drop_drop,
          List.take_append_drop]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega),
        List.drop_eq_nil_of_le (i := max i (min n.val ns.length)) (by omega),List.append_nil]
    have values := positioned piece
    have split' : ((ns.drop i).take (n.val-i)).Nodup ∧
        (ns.drop (max i (min n.val ns.length))).Nodup ∧
        List.Disjoint ((ns.drop i).take (n.val-i)) (ns.drop (max i (min n.val ns.length))) := by
      have := once.sublist (List.drop_sublist i ns)
      rw [cut,List.nodup_append'] at this
      exact this
    have apart : ∀ x ∈ ns, ∀ y ∈ v.val, x ≠ y := by
      rintro x one y two rfl
      have := (own x one).symm.trans (outs x two).2
      cases this
      exact lone held
    have ahead : ∀ r ∈ rows, r.value ∈ v.val → False := by
      intro r hit mem
      rcases prior.each r hit with ⟨here,_⟩ | ⟨m',later,p',known,_,upper⟩
      · exact apart _ (List.mem_of_mem_drop here) _ mem rfl
      have same := upper.symm.trans (outs _ mem).2
      have eq : p'.body = p.body := by
        have := Option.some.inj same
        injection this
      obtain ⟨q,got,_,back⟩ := all m' (List.mem_cons_of_mem _ later)
      cases Option.some.inj (known.symm.trans got)
      have := (back (eq ▸ held)).symm.trans ((congrArg write eq).trans mine)
      cases Option.some.inj this
      exact fresh later
    refine ⟨next.trans prior.grow,?_,fun r hit => ?_⟩
    · simp only [List.map_append,List.map_map,values]
      have rhs : List.map ((fun r : scope.Row => r.value) ∘ assignment p.body) v.val = v.val := by
        conv_rhs => rw [← List.map_id v.val]
        rfl
      rw [rhs,List.nodup_append',List.nodup_append']
      refine ⟨⟨split'.1,single,fun x one two => ?_⟩,prior.once,fun x one two => ?_⟩
      · exact apart x (List.mem_of_mem_drop (List.mem_of_mem_take one)) x two rfl
      obtain ⟨r,hit,rfl⟩ := List.mem_map.mp two
      rcases List.mem_append.mp one with one | one
      · rcases prior.each r hit with ⟨here,_⟩ | ⟨m',later,p',known,held',upper⟩
        · exact split'.2.2 one here
        have := (own _ (List.mem_of_mem_drop (List.mem_of_mem_take one))).symm.trans upper
        cases this
        exact lone held'
      exact ahead r hit one
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · left
        have inPart : r.value ∈ (ns.drop i).take (n.val-i) := by
          rw [← values]
          exact List.mem_map_of_mem hit
        refine ⟨List.mem_of_mem_take inPart,fun late => split'.2.2 inPart ?_⟩
        rw [show j = max i (min n.val ns.length) + (j - max i (min n.val ns.length)) by
          have := prior.grow; omega,← List.drop_drop] at late
        exact List.mem_of_mem_drop late
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact .inr ⟨m,List.mem_cons_self,p,member,held,(outs x mem).2⟩
    rcases prior.each r hit with ⟨here,out⟩ | ⟨m',later,rest⟩
    · left
      refine ⟨?_,out⟩
      rw [cut]
      exact List.mem_append_right _ here
    exact .inr ⟨m',List.mem_cons_of_mem _ later,rest⟩

/-- The rows of one level, each with the body whose output it is. -/
private theorem level_rows (part : Sole g bodies nodes side up write) (listed : Listed g)
    (single : Distinct g) (here : bodies o) (lone : ¬Holder g o.val) {rs}
    (rows : Ownership.Written g o rs) : (rs.map (·.value)).Nodup ∧ ∀ r ∈ rs,
      nodes r.value ∧ ∃ j, up r.value = some (.body j) ∧ (j = o ∨ Holder g j.val ∧
        ∃ m p, write j = some m ∧ g.members.val[m.val]? = some p ∧ p.owner = o) := by
  have inside := written_inside part here rows
  obtain ⟨a,body,stead⟩ := part.body o here
  obtain ⟨c,ns,k,left,right,again,⟨v,row,rfl⟩,mixed,tail,rfl⟩ := rows
  cases Option.some.inj (body.symm.trans again)
  obtain ⟨w,same,once,free⟩ := stead.output
  cases Option.some.inj (row.symm.trans same)
  have props := single o a body
  have woke := weave part (fun x hit => (free x hit).2) once lone mixed props stead.members
  have values := positioned tail
  constructor
  · rw [List.map_append,List.nodup_append',values]
    refine ⟨woke.once,once.sublist (List.drop_sublist _ _),fun x one two => ?_⟩
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp one
    rcases woke.each r hit with ⟨_,out⟩ | ⟨m,_,p,_,held,upper⟩
    · exact out two
    cases (free _ (List.mem_of_mem_drop two)).2.symm.trans upper
    exact lone held
  intro r hit
  refine ⟨inside r hit,?_⟩
  rcases List.mem_append.mp hit with hit | hit
  · rcases woke.each r hit with ⟨own,_⟩ | ⟨m,mem,p,read,held,upper⟩
    · exact ⟨o,(free _ (List.mem_of_mem_drop own)).2,.inl rfl⟩
    obtain ⟨q,got,_,back⟩ := stead.members m mem
    cases Option.some.inj (read.symm.trans got)
    obtain ⟨_,at_,owner⟩ := listed.2 o a body m mem
    cases Option.some.inj (read.symm.trans at_)
    exact ⟨p.body,upper,.inr ⟨held,m,p,back held,read,owner⟩⟩
  have mem : r.value ∈ v.val := by
    have : r.value ∈ right.map (·.value) := List.mem_map_of_mem hit
    rw [values] at this
    exact List.mem_of_mem_drop this
  exact ⟨o,(free _ mem).2,.inl rfl⟩

/-- All written rows of all levels are different expressions. -/
private theorem rows_once (part : Sole g bodies nodes side up write) (listed : Listed g)
    (single : Distinct g) (built : Built g bodies s) (form : Hoisting g s) :
    (s.levels.val.flatMap fun l => l.written.val.map (·.value)).Nodup ∧
      ∀ x ∈ s.levels.val.flatMap fun l => l.written.val.map (·.value),
        nodes x ∧ ∃ j, up x = some (.body j) := by
  have each : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.written.val ≠ [] →
      (l.written.val.map (·.value)).Nodup ∧ ¬Holder g i.val ∧ ∀ r ∈ l.written.val,
        nodes r.value ∧ ∃ j, up r.value = some (.body j) ∧ (j = i ∨ Holder g j.val ∧
          ∃ m p, write j = some m ∧ g.members.val[m.val]? = some p ∧ p.owner = i) := by
    intro i l read filled
    obtain ⟨here,rows,taken⟩ := built.owned i l read filled
    have lone : ¬Holder g i.val := fun held => taken (form.unused i.val l read held).1
    obtain ⟨one,two⟩ := level_rows part listed single here lone rows
    exact ⟨one,lone,two⟩
  have index : ∀ l ∈ s.levels.val, ∃ i : graph.Instance, s.levels.val[i.val]? = some l := by
    intro l mem
    obtain ⟨i,low,get⟩ := List.mem_iff_getElem.mp mem
    have cap := low.trans_le s.levels.property
    exact ⟨Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at cap ⊢; omega),by
      change s.levels.val[i]? = _
      rw [List.getElem?_eq_getElem low,get]⟩
  constructor
  · rw [List.nodup_flatMap]
    constructor
    · intro l mem
      obtain ⟨i,read⟩ := index l mem
      by_cases filled : l.written.val = []
      · simp [filled]
      exact (each i l read filled).1
    rw [List.pairwise_iff_getElem]
    intro a b low high less x one two
    obtain ⟨r,hit,eq⟩ := List.mem_map.mp one
    obtain ⟨q,mem,eq'⟩ := List.mem_map.mp two
    have cap := high.trans_le s.levels.property
    have cap' := low.trans_le s.levels.property
    obtain ⟨i,rfl⟩ : ∃ w : graph.Instance, w.val = a := ⟨Usize.ofNatCore a (by
      simp [Usize.max,Usize.numBits] at cap' ⊢
      omega),rfl⟩
    obtain ⟨j,rfl⟩ : ∃ w : graph.Instance, w.val = b := ⟨Usize.ofNatCore b (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    obtain ⟨_,free,first⟩ := each i _ (List.getElem?_eq_getElem low) (List.ne_nil_of_mem hit)
    obtain ⟨_,free',second⟩ := each j _ (List.getElem?_eq_getElem high) (List.ne_nil_of_mem mem)
    obtain ⟨_,k,upper,cases'⟩ := first r hit
    obtain ⟨_,k',upper',cases''⟩ := second q mem
    rw [eq] at upper
    rw [eq'] at upper'
    have same : k = k' := by
      have := Option.some.inj (upper.symm.trans upper')
      injection this
    subst same
    have : i = j := by
      rcases cases' with rfl | ⟨held,m,p,wrote,read,owner⟩
      · rcases cases'' with rfl | ⟨held,_⟩
        · rfl
        exact (free held).elim
      rcases cases'' with rfl | ⟨_,m',p',wrote',read',owner'⟩
      · exact (free' held).elim
      cases Option.some.inj (wrote.symm.trans wrote')
      cases Option.some.inj (read.symm.trans read')
      exact owner.symm.trans owner'
    subst this
    exact Nat.lt_irrefl _ less
  intro x hit
  obtain ⟨l,mem,hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨r,member,rfl⟩ := List.mem_map.mp hit
  have hit := member
  obtain ⟨i,read⟩ := index l mem
  obtain ⟨_,_,all⟩ := each i l read (List.ne_nil_of_mem hit)
  obtain ⟨inside,j,upper,_⟩ := all r hit
  exact ⟨inside,j,upper⟩

/-- A part that belongs to this expression alone. -/
private def picked : Address → Option graph.Node
  | (_,.inr .Fallback) => none
  | (n,_) => some n

private def beside : Address → Nat
  | (_,.inr .Fallback) => 1
  | _ => 0

private def kids (g : graph.Graph) (n : graph.Node) : List graph.Node :=
  match g.nodes.val[n.val]? with
  | some e => ((children g e.term).getD []).filterMap picked
  | none => []

private theorem aimed (es : List Address)
    (once : (es.flatMap SourceImage.Discovery.target).Nodup) : (es.filterMap picked).Nodup := by
  have same : ∀ es : List Address, es.flatMap SourceImage.Discovery.target =
      (es.filterMap picked).map Job.row := by
    intro es
    induction es with
    | nil => rfl
    | cons x es ih =>
      rw [List.flatMap_cons,ih]
      obtain ⟨n,tag⟩ := x
      rcases tag with k | pos
      · rfl
      cases pos <;> rfl
  rw [same] at once
  exact List.Nodup.of_map _ once

private theorem fallback_of {x : Address} (h : picked x = none) : x.2 = .inr .Fallback := by
  obtain ⟨n,k | pos⟩ := x
  · cases h
  cases pos <;> first | rfl | cases h

private theorem picked_of {x : Address} {m} (h : picked x = some m) :
    x.1 = m ∧ x.2 ≠ .inr .Fallback := by
  obtain ⟨n,k | pos⟩ := x
  · cases h
    exact ⟨rfl,by simp⟩
  cases pos <;> first | (cases h; exact ⟨rfl,by simp⟩) | cases h

private def weight (price : graph.Node → Nat) (x : Address) : Nat :=
  match picked x with
  | some m => 4 * price m
  | none => 2

private theorem shared (price : graph.Node → Nat) (es : List Address) :
    (es.map (weight price)).sum =
      (4 * ((es.filterMap picked).map price).sum + 2 * (es.map beside).sum : Nat) := by
  induction es with
  | nil => rfl
  | cons x es ih =>
    have one : weight price x + 4 * ((es.filterMap picked).map price).sum =
        (4 * (((x :: es).filterMap picked).map price).sum + 2 * beside x : Nat) := by
      obtain ⟨n,k | pos⟩ := x
      · simp [weight,picked,beside,Nat.mul_add]
      cases pos <;> simp [weight,picked,beside,Nat.mul_add,Nat.add_comm]
      rfl
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem unshared (es : List Address) (all : ∀ x ∈ es, beside x = 0) :
    (es.map beside).sum = 0 :=
  List.sum_eq_zero fun y hit => by
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    exact all x mem

private theorem argued (ns : List graph.Node) : ((arguments ns).map beside).sum = 0 := by
  apply unshared
  intro x hit
  unfold arguments at hit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
  rfl

private theorem paid_once {t es} (parts : children g t = some es) :
    cost t + 2 * (es.map beside).sum ≤ 4 := by
  cases t with
  | Dot n m x o k =>
    cases o with
    | none =>
      cases Option.some.inj parts
      simp [cost,beside,tagged]
    | some r =>
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp parts
      simp [cost,beside,tagged,argued]
  | Call n r =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp parts
    simp [cost,beside,tagged,argued]
  | Capture r | List r =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp parts
    rw [unshared _ fun x hit => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit; rfl]
    simp [cost]
  | Select n r =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp parts
    rw [List.map_cons,List.sum_cons,
      unshared _ fun x hit => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit; rfl]
    simp [cost,beside,tagged]
  | Comparison n k =>
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp parts
    rw [List.map_cons,List.sum_cons,
      unshared _ fun x hit => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit; rfl]
    simp [cost,beside,tagged]
  | _ =>
    cases Option.some.inj parts
    simp [cost,beside,tagged]

/-- What detection builds for all written rows costs at most four nodes for each stored node. -/
theorem priced_rows (part : Sole g bodies nodes side up write)
    (grace : ∀ e ∈ g.nodes.val, ∀ x l q, e.term = .Grace x l q →
      ∃ c k, g.nodes.val[x.val]? = some c ∧ c.term = .Read k)
    (listed : Listed g) (single : Distinct g) (built : Built g bodies s) (form : Hoisting g s) :
    ∃ w : graph.Node → Nat, (∀ l ∈ s.levels.val, ∀ r ∈ l.written.val, Paid g (w r.value) r.value) ∧
      ((s.levels.val.flatMap fun l => l.written.val.map (·.value)).map w).sum ≤
        4 * g.nodes.val.length := by
  classical
  obtain ⟨once,inside⟩ := rows_once part listed single built form
  have cap := g.nodes.property
  let whole : List graph.Node := List.ofFn fun i : Fin g.nodes.val.length =>
    Usize.ofNatCore i.val (by
      have := i.isLt
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega)
  have distinct : whole.Nodup := by
    refine List.nodup_ofFn.mpr fun a b eq => ?_
    exact Fin.ext (congrArg (fun x : Usize => x.val) eq)
  have size : whole.length = g.nodes.val.length := List.length_ofFn
  have every : ∀ n : graph.Node, n.val < g.nodes.val.length → n ∈ whole := by
    intro n low
    refine List.mem_ofFn.mpr ⟨⟨n.val,low⟩,?_⟩
    exact UScalar.eq_of_val_eq rfl
  have known : ∀ n, nodes n → n ∈ whole.filter fun n => decide (nodes n) := by
    intro n here
    obtain ⟨e,_,read,_⟩ := part.node n here
    exact List.mem_filter.mpr ⟨every n (List.getElem?_eq_some_iff.mp read).choose,
      decide_eq_true here⟩
  have child : ∀ n, nodes n → (kids g n).Nodup ∧ ∀ x ∈ kids g n, nodes x ∧ up x = some (.row n) :=
      by
    intro n here
    obtain ⟨e,es,read,order,lone,parts,_⟩ := part.node n here
    unfold kids
    simp only [read,order,Option.getD_some]
    refine ⟨aimed es lone,fun x hit => ?_⟩
    obtain ⟨y,mem,eq⟩ := List.mem_filterMap.mp hit
    obtain ⟨rfl,own⟩ := picked_of eq
    exact (parts y mem).2 own
  have real : ∀ n ∈ whole.filter (fun n => decide (nodes n)), nodes n :=
    fun n hit => of_decide_eq_true (List.mem_filter.mp hit).2
  have supply : ((s.levels.val.flatMap fun l => l.written.val.map (·.value)) ++
      (whole.filter fun n => decide (nodes n)).flatMap (kids g)).Subperm
        (whole.filter fun n => decide (nodes n)) := by
    refine List.Nodup.subperm ?_ ?_
    · rw [List.nodup_append']
      refine ⟨once,List.nodup_flatMap.mpr ⟨fun n hit => (child n (real n hit)).1,?_⟩,
        fun x one two => ?_⟩
      · refine (distinct.filter _).imp_of_mem ?_
        intro a b one two ne x first second
        have := ((child a (real a one)).2 x first).2.symm.trans ((child b (real b two)).2 x
            second).2
        cases this
        exact ne rfl
      obtain ⟨a,mem,hit⟩ := List.mem_flatMap.mp two
      obtain ⟨_,j,upper⟩ := inside x one
      have := upper.symm.trans ((child a (real a mem)).2 x hit).2
      cases this
    intro x hit
    rcases List.mem_append.mp hit with hit | hit
    · exact known x (inside x hit).1
    obtain ⟨a,mem,hit⟩ := List.mem_flatMap.mp hit
    exact known x ((child a (real a mem)).2 x hit).1
  obtain ⟨price,seen,data⟩ := Clauses.CopyWalk.price_rows supply
  have light : ∀ n, side n → Paid g 2 n := by
    intro n here
    have leaf : ∀ m c k, g.nodes.val[m.val]? = some c → c.term = .Read k → Paid g 1 m :=
      fun m c k read form => .intro (w := fun _ => 0) read (by rw [form]; rfl) (by simp)
        (by simp [form,cost])
    obtain ⟨e,read,shape⟩ := part.side n here
    rcases shape with ⟨k,form'⟩ | ⟨o,left,right,form',_⟩
    · refine .intro (w := fun _ => 0) read (by rw [form']; rfl) (by simp) (by simp [form',cost])
    obtain ⟨c,k,inner,plain⟩ := grace e (List.mem_of_getElem? read) o left right form'
    exact .intro (w := fun _ => 1) read (by rw [form']; rfl)
      (by simpa [tagged] using leaf o c k inner plain) (by simp [form',cost])
  have pay : ∀ k n, n ∈ seen → price n = k → Paid g (4 * k) n := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n hit eq
      obtain ⟨sub,value⟩ := data.valid n hit
      obtain ⟨e,es,read,order,lone,parts,_⟩ := part.node n (real n (data.used hit))
      have list : kids g n = es.filterMap picked := by
        unfold kids
        simp only [read,order,Option.getD_some]
      rw [list] at sub value
      refine .intro (w := weight price) read order (fun x mem => ?_) ?_
      · unfold weight
        cases own : picked x with
        | none => exact light _ ((parts x mem).1 (fallback_of own))
        | some m =>
          obtain ⟨rfl,_⟩ := picked_of own
          have kid : x.1 ∈ es.filterMap picked := List.mem_filterMap.mpr ⟨x,mem,own⟩
          have less : price x.1 ≤ ((es.filterMap picked).map price).sum :=
            List.single_le_sum (by simp) _ (List.mem_map_of_mem kid)
          exact ih (price x.1) (by omega) x.1 (sub kid) rfl
      rw [shared]
      have := paid_once order
      omega
  refine ⟨fun n => 4 * price n,fun l mem r hit => pay _ _ (data.roots ?_) rfl,?_⟩
  · exact List.mem_flatMap.mpr ⟨l,mem,List.mem_map_of_mem hit⟩
  have all := data.bound
  have less := (List.length_filter_le (fun n => decide (nodes n)) whole).trans_eq size
  have scale : ∀ xs : List graph.Node, (xs.map fun n => 4 * price n).sum = 4 * (xs.map price).sum :=
      by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  rw [scale]
  omega

end RustM4.Configured.SourceSettling
