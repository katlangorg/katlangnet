import Proofs.M4.SourceEnteringArms
import Proofs.M4.SourceDiscoveryCatalog
import Proofs.M4.SourceSettlingSole
import Proofs.M4.SourceScheduledResolutionCarried
import Proofs.M4.SourceScheduledChecksArms

/-! The price of a copy, from the whole loaded program. Every expression has one
holder: the body that opens it, the body that states it as a row, or the
expression that has it as an operand. So all bodies and expressions of the
program together can pay for every visit of a copy, whichever body it starts
from. Only the stored names of dots are paid for separately. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership Clauses Clauses.CopyWalk SourceImage.Discovery
open SourceSettling (Sole)
open SourceScheduledResolution (Homed)
open SourceAdmission.SourceBranches.Expansion hiding arguments

variable {g : graph.Graph} {text : Slice materialization.Original}
  {one two : graph.Instance → Prop} {here there side : graph.Node → Prop}
  {home : graph.Node → Option graph.Instance} {up : graph.Node → Option Job}
  {write : graph.Instance → Option graph.Member}

/-- All handles below a length, each once. -/
private theorem handles (n : Nat) :
    ∃ xs : List Usize, xs.Nodup ∧ xs.length ≤ n ∧ ∀ i : Usize, i ∈ xs ↔ i.val < n := by
  induction n with
  | zero => exact ⟨[],List.nodup_nil,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨xs,once,few,all⟩ := ih
    by_cases fits : ∃ i : Usize, i.val = n
    · obtain ⟨i,eq⟩ := fits
      refine ⟨i::xs,List.nodup_cons.mpr ⟨fun hit => by have := (all i).mp hit; omega,once⟩,
        by simpa using few,fun j => ?_⟩
      rw [List.mem_cons,all]
      constructor
      · rintro (rfl | low) <;> omega
      intro low
      by_cases same : j.val = n
      · exact .inl (UScalar.eq_of_val_eq (same.trans eq.symm))
      exact .inr (by omega)
    refine ⟨xs,once,few.trans (Nat.le_succ n),fun j => (all j).trans ⟨fun low => by omega,fun low => ?_⟩⟩
    have : j.val ≠ n := fun eq => fits ⟨j,eq⟩
    omega

/-- Lists with different owners have no common entry. -/
private theorem keyed {α β γ : Type} {xs : List α} {f : α → List β} {key : β → γ} {owner : α → γ}
    (once : xs.Nodup) (inj : ∀ a b, owner a = owner b → a = b) (each : ∀ a ∈ xs, (f a).Nodup)
    (held : ∀ a ∈ xs, ∀ b ∈ f a, key b = owner a) : (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨each,once.pairwise_of_forall_ne fun a left b right apart => ?_⟩
  exact fun c atA atB => apart (inj a b ((held a left c atA).symm.trans (held b right c atB)))

private theorem gather {α β : Type} (xs : List α) {f a b : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (a x ++ b x)) :
    (xs.flatMap f).Perm (xs.flatMap a ++ xs.flatMap b) :=
  (List.Perm.flatMap_left xs h).trans (List.flatMap_append_perm xs a b).symm

/-- A part of all stored lists is no longer than all of them. -/
private theorem part_sum {α : Type} (ys : List α) (f : α → Nat) {xs : List Usize} (once : xs.Nodup)
    (low : ∀ i ∈ xs, i.val < ys.length) :
    (xs.map fun i => (ys[i.val]?.map f).getD 0).sum ≤ (ys.map f).sum := by
  have sub : (xs.map fun i : Usize => i.val).Subperm (List.range ys.length) :=
    (once.map fun _ _ h => UScalar.eq_of_val_eq h).subperm fun n hit => by
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
      exact List.mem_range.mpr (low i mem)
  have all : (List.range ys.length).map (fun i => (ys[i]?.map f).getD 0) = ys.map f := by
    apply List.ext_getElem (by simp)
    intro i small _
    have : i < ys.length := by simpa using small
    simp [this]
  obtain ⟨zs,perm,part⟩ := sub
  have same := (perm.map fun i => (ys[i]?.map f).getD 0).sum_eq
  have less := (part.map fun i => (ys[i]?.map f).getD 0).sum_le_sum fun _ _ => Nat.zero_le _
  rw [all] at less
  rw [List.map_map] at same
  exact same.symm.le.trans less

/-- The open targets and the output rows that a body states. -/
private def opens (g : graph.Graph) (i : graph.Instance) : List graph.Node :=
  (((g.bodies.val[i.val]?).bind fun a => g.rows.val[a.opens.val]?).map (·.val)).getD []

private def stated (g : graph.Graph) (i : graph.Instance) : List graph.Node :=
  (((g.bodies.val[i.val]?).bind fun a => g.rows.val[a.output.val]?).map (·.val)).getD []

/-- The operands of an expression without the stored name of a dot. -/
private def operands (g : graph.Graph) (n : graph.Node) : List graph.Node :=
  ((Pool.edges g n).flatMap target).flatMap Pool.nodes

private theorem operand {n x : graph.Node} (hit : x ∈ operands g n) :
    ∃ y ∈ Pool.edges g n, y.2 ≠ .inr .Fallback ∧ y.1 = x := by
  obtain ⟨j,mem,at_⟩ := List.mem_flatMap.mp hit
  obtain ⟨⟨y,role⟩,edge,same⟩ := List.mem_flatMap.mp mem
  by_cases fall : role = .inr .Fallback
  · subst fall
    cases same
  have one_ : target (y,role) = [.row y] := by
    rcases role with k | p
    · rfl
    cases p <;> first | rfl | exact (fall rfl).elim
  rw [one_] at same
  cases List.mem_singleton.mp same
  exact ⟨_,edge,fall,(List.mem_singleton.mp at_).symm⟩

/-- An expression and what is added for it pay for its operands. -/
private theorem pays (valid : ReadFallbacks g) {n : graph.Node} {e es}
    (read : g.nodes.val[n.val]? = some e) (order : children g e.term = some es) :
    ((n :: Pool.extra g (.row n)).flatMap (Pool.down g)).Perm
      (operands g n ++ Pool.extra g (.row n)) := by
  have step := Pool.written_pays (.row read order) fun m _ => Pool.short_edges valid m
  have head : (expression n es e.term).head = .row n := by cases e.term <;> rfl
  have eq : Pool.edges g n = es := by simp [Pool.edges,read,order]
  have rows : (expression n es e.term).below.flatMap Pool.nodes = operands g n := by
    rw [operands,eq]
    cases form : e.term <;> try rfl
    rw [form] at order
    cases Option.some.inj order
    rfl
  simpa only [Pool.Pays,head,rows,Pool.bodies,Pool.nodes,List.flatMap_nil,List.nil_append,
    List.singleton_append] using step

private theorem position {es : List Address} {term : graph.Term} {k : graph.Node}
    (ordered : children g term = some es) (hit : (k,.inr .Fallback) ∈ es) :
    ∃ n key site args, term = .Dot n key site args k := by
  cases term
  case Dot a b c args f =>
    cases args
    · simp [children] at ordered
      subst es
      simp [tagged] at hit
      subst k
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
    subst k
    exact ⟨_,_,_,_,rfl⟩
  case Capture | List | Call | Select | Comparison =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
  all_goals
    simp [children] at ordered
    subst es
    simp [tagged] at hit

/-- The stored name of a dot adds at most two visits. -/
private theorem few_extra (valid : ReadFallbacks g) (n : graph.Node) :
    (Pool.extra g (.row n)).length ≤ 2 := by
  have none_ : ∀ es : List Address, (∀ x ∈ es, x.2 ≠ .inr .Fallback) →
      es.flatMap (Pool.spare g) = [] := by
    intro es all
    refine List.flatMap_eq_nil_iff.mpr fun x hit => ?_
    obtain ⟨m,k|p⟩ := x
    · rfl
    cases p <;> first | rfl | exact (all _ hit rfl).elim
  have args : ∀ xs : List graph.Node, (arguments xs).flatMap (Pool.spare g) = [] := fun xs =>
    none_ _ fun x hit => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      exact nofun
  change ((Pool.edges g n).flatMap (Pool.spare g)).length ≤ 2
  unfold Pool.edges
  cases read : g.nodes.val[n.val]? with
  | none => simp
  | some e =>
    cases order : children g e.term with
    | none => simp [order]
    | some es =>
      simp only [order,Option.bind_some,Option.getD_some]
      cases form : e.term <;> rw [form] at order
      case Dot m key site list f =>
        have name_ : (Pool.down g f).length ≤ 1 := by
          obtain ⟨v,at_,shape⟩ := valid e (List.mem_of_getElem? read) _ _ _ _ _ form
          rcases shape with ⟨_,plain⟩ | ⟨_,_,_,_,_,wrap,_⟩
          · simp [Pool.down,Pool.edges,at_,plain,children]
          simp [Pool.down,Pool.edges,at_,wrap,children,tagged]
        cases list with
        | none =>
          cases Option.some.inj order
          simpa [tagged,Pool.spare] using name_
        | some r =>
          obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp order
          simpa [tagged,Pool.spare,args] using name_
      all_goals
        rw [none_ es fun x hit fall => by
          obtain ⟨m,_⟩ := x
          cases fall
          obtain ⟨_,_,_,_,eq⟩ := position order hit
          cases eq]
        exact Nat.zero_le _

/-- The catalog of all bodies and expressions in two regions. -/
theorem region_catalog (saved : Headers g text) (valid : ReadFallbacks g) (own : OwnArms g)
    (homes : Homed g one here home) (sole : Sole g two there side up write) :
    ∃ c : Catalog g text, (∀ i, one i → two i → i ∈ c.domain) ∧
      c.space ≤ (6 * g.nodes.val.length : Nat) + 5 * g.bodies.val.length +
        2 * (g.bodies.val.map fun a => a.properties.val.length).sum +
          SourceScheduledChecks.arms g := by
  classical
  obtain ⟨bs,bodiesOnce,bodiesFew,bodiesAll⟩ := handles g.bodies.val.length
  obtain ⟨ns,nodesOnce,nodesFew,nodesAll⟩ := handles g.nodes.val.length
  let dom : List graph.Instance := bs.filter fun i => decide (one i ∧ two i)
  let held : List graph.Node := ns.filter fun n => decide (here n ∧ there n)
  let exprs := held.flatMap fun n => n :: Pool.extra g (.row n)
  have inDom : ∀ i, i ∈ dom ↔ one i ∧ two i := by
    intro i
    simp only [dom,List.mem_filter,decide_eq_true_eq,bodiesAll]
    refine ⟨And.right,fun both => ⟨?_,both⟩⟩
    obtain ⟨_,read,_⟩ := homes.body i both.1
    exact (List.getElem?_eq_some_iff.mp read).choose
  have inHeld : ∀ n, n ∈ held ↔ here n ∧ there n := by
    intro n
    simp only [held,List.mem_filter,decide_eq_true_eq,nodesAll]
    refine ⟨And.right,fun both => ⟨?_,both⟩⟩
    obtain ⟨_,_,read,_⟩ := homes.node n both.1
    exact (List.getElem?_eq_some_iff.mp read).choose
  have domOnce : dom.Nodup := bodiesOnce.filter _
  have heldOnce : held.Nodup := nodesOnce.filter _
  -- What a body of both regions states.
  have rows : ∀ i, one i → two i → ∃ a u v, g.bodies.val[i.val]? = some a ∧
      g.rows.val[a.opens.val]? = some u ∧ g.rows.val[a.output.val]? = some v ∧
      opens g i = u.val ∧ stated g i = v.val ∧ u.val.Nodup ∧ v.val.Nodup ∧
      (∀ n ∈ u.val, (here n ∧ there n) ∧ home n = some i) ∧
      ∀ n ∈ v.val, (here n ∧ there n) ∧ home n = none ∧ up n = some (.body i) := by
    intro i left right
    obtain ⟨a,read,stead⟩ := homes.body i left
    obtain ⟨_,again,rooted⟩ := sole.body i right
    cases Option.some.inj (read.symm.trans again)
    obtain ⟨u,atU,uOnce,_,uAll⟩ := stead.opens
    obtain ⟨_,atU',uMore⟩ := rooted.opens
    cases Option.some.inj (atU.symm.trans atU')
    obtain ⟨v,atV,vAll⟩ := stead.output
    obtain ⟨_,atV',vOnce,vMore⟩ := rooted.output
    cases Option.some.inj (atV.symm.trans atV')
    exact ⟨a,u,v,read,atU,atV,by simp [opens,read,atU],by simp [stated,read,atV],uOnce,vOnce,
      fun n hit => ⟨⟨(uAll n hit).1,uMore n hit⟩,(uAll n hit).2⟩,
      fun n hit => ⟨⟨(vAll n hit).1,(vMore n hit).1⟩,(vAll n hit).2,(vMore n hit).2⟩⟩
  -- What an expression of both regions states.
  have parts : ∀ n, here n → there n → ∃ e es, g.nodes.val[n.val]? = some e ∧
      children g e.term = some es ∧ Pool.edges g n = es ∧ (operands g n).Nodup ∧
      (∀ x ∈ operands g n, (here x ∧ there x) ∧ home x = none ∧ up x = some (.row n)) ∧
      ∀ i, e.term = .Block i → one i ∧ two i := by
    intro n left right
    obtain ⟨e,es,read,order,all,blocks⟩ := homes.node n left
    obtain ⟨_,_,again,same,once,each,more⟩ := sole.node n right
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (order.symm.trans same)
    have eq : Pool.edges g n = es := by simp [Pool.edges,read,order]
    refine ⟨e,es,read,order,eq,?_,fun x hit => ?_,fun i form => ⟨blocks i form,more i form⟩⟩
    · rw [operands,eq]
      refine keyed (key := Job.row) (owner := id) once (fun _ _ h => h) (fun j _ => ?_)
        fun j _ x hit => ?_
      · cases j <;> simp [Pool.nodes]
      cases j <;> simp [Pool.nodes] at hit ⊢
      exact hit
    obtain ⟨y,mem,role,rfl⟩ := operand hit
    rw [eq] at mem
    obtain ⟨there_,holder⟩ := (each y mem).2 role
    exact ⟨⟨(all y mem).1,there_⟩,(all y mem).2,holder⟩
  have supply : (dom.flatMap (fun i => opens g i ++ stated g i) ++
      exprs.flatMap (Pool.down g)).Subperm exprs := by
    have below : (exprs.flatMap (Pool.down g)).Perm
        (held.flatMap (operands g) ++ held.flatMap fun n => Pool.extra g (.row n)) := by
      rw [List.flatMap_assoc]
      refine gather held fun n hit => ?_
      obtain ⟨one_,two_⟩ := (inHeld n).mp hit
      obtain ⟨e,es,read,order,_⟩ := parts n one_ two_
      exact pays valid read order
    have whole : exprs.Perm (held ++ held.flatMap fun n => Pool.extra g (.row n)) := by
      have all := gather held (f := fun n => n :: Pool.extra g (.row n)) (a := fun n => [n])
        (b := fun n => Pool.extra g (.row n)) fun _ _ => .refl _
      simpa using all
    have left : (dom.flatMap fun i => opens g i ++ stated g i).Perm
        (dom.flatMap (opens g) ++ dom.flatMap (stated g)) := gather dom fun _ _ => .refl _
    have first : ((dom.flatMap (opens g) ++ dom.flatMap (stated g)) ++
        held.flatMap (operands g)).Subperm held := by
      have opened : ∀ n ∈ dom.flatMap (opens g), (here n ∧ there n) ∧ ∃ i, home n = some i := by
        intro n hit
        obtain ⟨i,mem,at_⟩ := List.mem_flatMap.mp hit
        obtain ⟨a,u,v,_,_,_,eq,_,_,_,all,_⟩ := rows i ((inDom i).mp mem).1 ((inDom i).mp mem).2
        rw [eq] at at_
        exact ⟨(all n at_).1,i,(all n at_).2⟩
      have put : ∀ n ∈ dom.flatMap (stated g), (here n ∧ there n) ∧ home n = none ∧
          ∃ i, up n = some (.body i) := by
        intro n hit
        obtain ⟨i,mem,at_⟩ := List.mem_flatMap.mp hit
        obtain ⟨a,u,v,_,_,_,_,eq,_,_,_,all⟩ := rows i ((inDom i).mp mem).1 ((inDom i).mp mem).2
        rw [eq] at at_
        exact ⟨(all n at_).1,(all n at_).2.1,i,(all n at_).2.2⟩
      have inner : ∀ n ∈ held.flatMap (operands g), (here n ∧ there n) ∧ home n = none ∧
          ∃ m, up n = some (.row m) := by
        intro n hit
        obtain ⟨m,mem,at_⟩ := List.mem_flatMap.mp hit
        obtain ⟨_,_,_,_,_,_,all,_⟩ := parts m ((inHeld m).mp mem).1 ((inHeld m).mp mem).2
        exact ⟨(all n at_).1,(all n at_).2.1,m,(all n at_).2.2⟩
      have one_ : (dom.flatMap (opens g)).Nodup := by
        refine keyed (key := home) (owner := some) domOnce (fun _ _ h => Option.some.inj h) ?_ ?_ <;>
          intro i mem <;>
          obtain ⟨a,u,v,_,_,_,eq,_,once,_,all,_⟩ := rows i ((inDom i).mp mem).1 ((inDom i).mp mem).2 <;>
          rw [eq]
        · exact once
        exact fun n hit => (all n hit).2
      have two_ : (dom.flatMap (stated g)).Nodup := by
        refine keyed (key := up) (owner := fun i => some (.body i)) domOnce
          (fun _ _ h => Job.body.inj (Option.some.inj h)) ?_ ?_ <;>
          intro i mem <;>
          obtain ⟨a,u,v,_,_,_,_,eq,_,once,_,all⟩ := rows i ((inDom i).mp mem).1 ((inDom i).mp mem).2 <;>
          rw [eq]
        · exact once
        exact fun n hit => (all n hit).2.2
      have three : (held.flatMap (operands g)).Nodup := by
        refine keyed (key := up) (owner := fun n => some (.row n)) heldOnce
          (fun _ _ h => Job.row.inj (Option.some.inj h)) ?_ ?_ <;>
          intro n mem <;>
          obtain ⟨_,_,_,_,_,once,all,_⟩ := parts n ((inHeld n).mp mem).1 ((inHeld n).mp mem).2
        · exact once
        exact fun x hit => (all x hit).2.2
      refine List.Nodup.subperm ?_ ?_
      · refine List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨one_,two_,?_⟩,three,?_⟩
        · intro n a b
          obtain ⟨_,i,eq⟩ := opened n a
          cases eq.symm.trans (put n b).2.1
        intro n a c
        rcases List.mem_append.mp a with a | b
        · obtain ⟨_,i,eq⟩ := opened n a
          cases eq.symm.trans (inner n c).2.1
        obtain ⟨_,_,i,eq⟩ := put n b
        obtain ⟨_,_,m,other⟩ := inner n c
        cases eq.symm.trans other
      intro n hit
      refine (inHeld n).mpr ?_
      rcases List.mem_append.mp hit with hit | c
      · rcases List.mem_append.mp hit with a | b
        · exact (opened n a).1
        exact (put n b).1
      exact (inner n c).1
    have paid := first.append (List.Subperm.refl (held.flatMap fun n => Pool.extra g (.row n)))
    rw [List.append_assoc] at paid
    exact ((left.append below).subperm.trans paid).trans whole.symm.subperm
  refine ⟨⟨dom,exprs,fun i => opens g i ++ stated g i,Pool.down g,Pool.properties g,Pool.arms g,
    ?_,?_,supply⟩,fun i left right => (inDom i).mpr ⟨left,right⟩,?_⟩
  · intro i mem
    obtain ⟨left,right⟩ := (inDom i).mp mem
    obtain ⟨a,u,v,read,atU,atV,eqU,eqV,_⟩ := rows i left right
    obtain ⟨_,again,stead⟩ := homes.body i left
    cases Option.some.inj (read.symm.trans again)
    obtain ⟨_,again,rooted⟩ := sole.body i right
    cases Option.some.inj (read.symm.trans again)
    refine ⟨a,header a,u,v,read,saved i a read,atU,atV,?_,?_,by rw [eqU,eqV],
      by simp [Pool.properties,read],by simp [Pool.arms,read]⟩
    · intro m hit
      obtain ⟨p,at_,_⟩ := rooted.members m hit
      exact ⟨p,at_⟩
    intro j hit
    refine (inDom j).mpr ?_
    rcases List.mem_append.mp hit with prop | arm
    · obtain ⟨m,at_,lookup⟩ := List.mem_filterMap.mp prop
      obtain ⟨p,get,rfl⟩ := Option.map_eq_some_iff.mp lookup
      have kind : a.kind ≠ .Family := fun kind => by
        rw [rooted.family kind] at at_
        cases at_
      obtain ⟨_,same,inside⟩ := stead.members kind m at_
      cases Option.some.inj (get.symm.trans same)
      obtain ⟨_,same,more,_⟩ := rooted.members m at_
      cases Option.some.inj (get.symm.trans same)
      exact ⟨inside,more⟩
    obtain ⟨x,at_,rfl⟩ := List.mem_map.mp arm
    by_cases kind : a.kind = .Family
    · exact ⟨stead.arms kind x at_,rooted.arms kind x at_⟩
    rw [own i a read kind x at_]
    exact ⟨left,right⟩
  · intro n mem
    obtain ⟨m,at_,hit⟩ := List.mem_flatMap.mp mem
    rcases List.mem_cons.mp hit with rfl | more
    · obtain ⟨left,right⟩ := (inHeld _).mp at_
      obtain ⟨e,es,read,order,eq,_,_,blocks⟩ := parts _ left right
      exact ⟨e,es,read,order,fun i form => (inDom i).mpr (blocks i form),by rw [Pool.down,eq]⟩
    obtain ⟨e,get,body⟩ := Pool.extra_term valid more
    have order : ∃ es, children g e.term = some es := by
      rcases body with ⟨_,form⟩ | ⟨_,_,_,form⟩ <;> rw [form] <;> exact ⟨_,rfl⟩
    obtain ⟨es,order⟩ := order
    refine ⟨e,es,get,order,fun i form => ?_,by simp [Pool.down,Pool.edges,get,order]⟩
    rcases body with ⟨_,other⟩ | ⟨_,_,_,other⟩ <;> cases form.symm.trans other
  have lengths : exprs.length ≤ 3 * g.nodes.val.length := by
    have each : ∀ xs : List graph.Node,
        (xs.flatMap fun n => n :: Pool.extra g (.row n)).length ≤ 3 * xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons n xs ih =>
        have := few_extra valid n
        simp only [List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
        omega
    have := each held
    have small : held.length ≤ ns.length := List.length_filter_le ..
    change (held.flatMap fun n => n :: Pool.extra g (.row n)).length ≤ _
    omega
  have few : dom.length ≤ g.bodies.val.length := (List.length_filter_le ..).trans bodiesFew
  have low : ∀ i ∈ dom, i.val < g.bodies.val.length := fun i hit =>
    (bodiesAll i).mp (List.mem_filter.mp hit).1
  have props := part_sum g.bodies.val (fun a => a.properties.val.length) domOnce low
  have branches := part_sum g.bodies.val (fun a => a.arms.val.length) domOnce low
  change (2 * exprs.length : Nat) + 5 * dom.length + 2 * (dom.map (Pool.properties g)).sum +
    (dom.map (Pool.arms g)).sum ≤ _
  unfold SourceScheduledChecks.arms
  change (dom.map (Pool.properties g)).sum ≤ _ at props
  change (dom.map (Pool.arms g)).sum ≤ _ at branches
  omega

end RustM4.Configured.SourceEntering
