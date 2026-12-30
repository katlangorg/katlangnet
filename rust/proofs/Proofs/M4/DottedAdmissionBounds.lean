import Proofs.M4.DottedAdmissionRegion

/-! A budget for the postorder pass and a subsequent first visit of
each part. The inner and outer scopes occur once in the survey even
when a large number of edges point at the same scope. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural ParentGraph RustM2

-- Resolve the model's overloaded expression notation to ordinary arithmetic here.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul


variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {p : Part}

def bodies : Part → Bool
  | .Body _ => true
  | _ => false

def wrappers (z : Size) : Part → Bool
  | .Body i => decide (2+z.count < i.val ∧ i.val < z.top)
  | _ => false

def scopeAt (j : Nat) : Part → Bool
  | .Body i => decide (j = i.val)
  | _ => false

def blockAt (z : Size) : Part → Bool
  | .Expr i => decide (z.terms = i.val)
  | _ => false

def tax (test : Part → Bool) (k : Nat) (p : Part) := if test p then k else 0

def cpu (z : Size) (d : Network) (p : Part) :=
  work z d p + 1 + 351 * (d.children p).length

def heap (z : Size) (d : Network) (p : Part) :=
  space z p + 32 * (d.children p).length

def upperW (z : Size) (p : Part) :=
  704 + tax bodies 351 p + tax (wrappers z) 942 p + tax (blockAt z) z.count p +
    tax (scopeAt (2+z.count)) (352*(z.count+1)) p +
    tax (scopeAt z.top) (7351*z.uses + 2*z.count + 702) p

def upperB (z : Size) (p : Part) :=
  65 + tax bodies 908 p + tax (wrappers z) 64 p + tax (blockAt z) 876 p +
    tax (scopeAt (2+z.count)) (32*(z.count+1)) p +
    tax (scopeAt z.top) (32*(z.uses+2)) p

private theorem member_cost {i : Nat} {ps : List graph.Member} {arcs}
    {xs} (shape : Group z i xs) (pairs : List.Forall₂ (Holds s.arena.members.val) xs ps)
    (edges : List.Forall₂ (memberEdge s.arena) ps arcs) :
    totalNames z arcs ≤ arcs.length * (if i ≤ 2+z.count then 1 else z.count) := by
  have links := shape.links
  clear shape
  induction pairs generalizing arcs with
  | nil => cases edges; simp [totalNames]
  | @cons x k xs ps h _ ih =>
    cases edges with
    | cons rel rest =>
      obtain ⟨p,get,_,value⟩ := h
      obtain ⟨q,_,get',_,eq⟩ := rel
      cases get.symm.trans get'
      subst eq
      have sub := ih rest (fun y hy => links y (List.mem_cons_of_mem _ hy))
      have before := (links x List.mem_cons_self).2.2.2.2.1
      have pos := z.domain.1
      simp only [totalNames,List.map_cons,List.sum_cons,capacity,List.length_cons,Nat.succ_mul]
      simp only [totalNames,capacity] at sub
      split_ifs at * <;> omega

private theorem body_price (h : familyChart z block s) {i : graph.Instance}
    {b arcs} (get : s.arena.bodies.val[i.val]? = some b)
    (edges : List.Forall₂ (memberEdge s.arena) b.properties.val arcs)
    (eq : d.children (.Body i) = bodyEdges b arcs true) :
    cpu z d (.Body i) ≤ upperW z (.Body i) ∧ heap z d (.Body i) ≤ upperB z (.Body i) := by
  have info := h.scopes _ _ get
  obtain ⟨xs,g,rel⟩ := info.fields
  have member := member_cost g rel edges
  have len : arcs.length ≤ width z i.val := by rw [←edges.length_eq,←rel.length_eq]; exact g.bound
  have count : (d.children (.Body i)).length ≤ arcs.length + 3 := by
    rcases info.kind with w|⟨t,kind,_⟩ <;>
      simp [bodyEdges,Structural.parents,info.parent,contents,Structural.payload, *]
  have total : totalNames z (d.children (.Body i)) = totalNames z arcs := by
    rcases info.kind with w|⟨t,kind,pos⟩
    · simp [eq,bodyEdges,Structural.parents,info.parent,contents,Structural.payload,w,totalNames,bare,capacity]
    have ne := ne_of_lt (alias_lt pos)
    simp [eq,bodyEdges,Structural.parents,info.parent,contents,Structural.payload,kind,totalNames,bare,
      rowEdge,capacity,ne]
  have limit := z.limits
  have idx : i.val ≤ z.top := by
    have := (List.getElem?_eq_some_iff.mp get).choose
    have n : s.arena.bodies.val.length = z.top + 1 := h.bodies
    omega
  have mem : space z (.Body i) ≤ 876 := by simp only [space,capacity]; split <;> omega
  simp only [cpu,work,heap,total,upperW,upperB,tax,scopeAt,blockAt,bodies,wrappers,
    Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
  have high : 2 + z.count < z.top := by unfold Size.top; omega
  unfold width at len
  by_cases low : i.val ≤ 2+z.count
  · rw [ite_eq_left low,Nat.mul_one] at member
    split_ifs at len ⊢ <;> omega
  rw [ite_eq_right low] at member
  by_cases root : i.val = z.top
  · have length : arcs.length ≤ z.uses + 2 := by split_ifs at len <;> omega
    have cost : arcs.length * z.count ≤ 7000*z.uses + 2*z.count := by
      have grow := Nat.mul_le_mul_right z.count length
      have fit := Nat.mul_le_mul_left z.uses limit.1
      rw [Nat.add_mul] at grow
      rw [Nat.mul_comm z.uses 7000] at fit
      omega
    split_ifs <;> omega
  have length : arcs.length ≤ 2 := by split_ifs at len <;> omega
  have small : z.count ≤ 120 := by
    have domain := z.domain
    unfold Family at domain
    unfold Size.top Size.levels at idx root
    omega
  have := Nat.mul_le_mul_right z.count length
  split_ifs <;> omega

theorem pointwise (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    (here : p ∈ d.nodes) : cpu z d p ≤ upperW z p ∧ heap z d p ≤ upperB z p := by
  have read := table.read _ here
  generalize eq : d.children p = arcs at read
  cases read with
  | body get pairs _ => exact body_price h get pairs eq
  | level get _ _ _ => simp [h.levels] at get
  | @expr i e es get kids =>
    have pos := (h.terms _ _ get).1
    have limit := z.limits
    generalize tm : e.term = t at pos
    generalize index : i.val = j at pos
    cases pos with
    | block =>
      simp [cpu,work,heap,space,eq,termEdges,tm,totalNames,bare,capacity,upperW,upperB,tax,
        scopeAt,blockAt,bodies,wrappers,index]
      first | omega | split_ifs <;> omega
    | @dot k r m f lt rx _ fb =>
      have low : 4 + 3*k < z.terms := by unfold Size.terms; omega
      simp only [cpu,work,heap,space,eq,termEdges,tm,totalNames,rowEdge,bare,capacity,upperW,
        upperB,tax,scopeAt,blockAt,bodies,wrappers,index,Option.toList_none,List.map_cons,
        List.map_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
        Bool.false_eq_true,decide_eq_true_eq,↓reduceIte]
      split_ifs <;> omega
    | literal =>
      simp [tm,Ownership.children] at kids
      simp [cpu,work,heap,space,eq,termEdges,tm,kids,totalNames,capacity,upperW,upperB,tax,
        scopeAt,blockAt,bodies,wrappers,index,Size.terms]
    | _ =>
      simp [tm,Ownership.children] at kids
      simp [cpu,work,heap,space,eq,termEdges,tm,kids,totalNames,capacity,upperW,upperB,tax,
        scopeAt,blockAt,bodies,wrappers,index,Size.terms]
      split_ifs <;> omega
  | rows get =>
    have key := List.mem_map_of_mem (f := fun a => a.val) (List.mem_of_getElem? get)
    rw [h.rows] at key
    simp [ready] at key
    have nz : z.terms ≠ 0 := by unfold Size.terms; omega
    rcases key with zero|one <;> simp [cpu,work,heap,space,totalNames,rowEdge,bare,
      capacity,upperW,upperB,tax,scopeAt,blockAt,bodies,wrappers, *]
  | patterns get =>
    rw [h.patterns] at get
    have eq' := List.mem_singleton.mp (List.mem_of_getElem? get)
    simp [cpu,work,heap,space,eq,eq',totalNames,capacity,upperW,upperB,tax,scopeAt,blockAt,bodies,wrappers]
  | head =>
    simp [cpu,work,heap,space,eq,totalNames,bare,capacity,upperW,upperB,tax,scopeAt,blockAt,bodies,wrappers]

private theorem charged_sum (xs : List Part) (test : Part → Bool) (k : Nat) :
    (xs.map (tax test k)).sum = (xs.filter test).length * k := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
    unfold tax
    split <;> simp [Nat.succ_mul,Nat.add_comm]

private theorem upper_sum (z : Size) (xs : List Part) :
    let b := (xs.filter bodies).length
    let l := (xs.filter (wrappers z)).length
    let x := (xs.filter (blockAt z)).length
    let i := (xs.filter (scopeAt (2+z.count))).length
    let o := (xs.filter (scopeAt z.top)).length
    (xs.map (upperW z)).sum = 704 * xs.length + b*351 + l*942 + x*z.count +
      i*(352*(z.count+1)) + o*(7351*z.uses + 2*z.count + 702) ∧
    (xs.map (upperB z)).sum = 65 * xs.length + b*908 + l*64 + x*876 +
      i*(32*(z.count+1)) + o*(32*(z.uses+2)) := by
  simp only [←charged_sum]
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,upperW,upperB] at ih ⊢
    omega

private theorem slot_count {xs : List Part} (one : xs.Nodup) (test : Part → Bool)
    (inject : ∀ p q, test p = true → test q = true → p = q) : (xs.filter test).length ≤ 1 := by
  have fit : (xs.filter test).length ≤ [()].length :=
    RustM4.fits (fun p _ => test p = true) (one.filter _) (fun p mem =>
      ⟨(),List.mem_cons_self,(List.mem_filter.mp mem).2⟩) (fun p _ q _ _ => inject p q)
  exact fit

private theorem scope_count {xs : List Part} (one : xs.Nodup) (k : Nat) :
    (xs.filter (scopeAt k)).length ≤ 1 := by
  apply slot_count one
  intro p q a b
  cases p <;> try contradiction
  cases q <;> try contradiction
  simp only [scopeAt,decide_eq_true_eq] at a b
  exact congrArg preflight.Part.Body (UScalar.eq_of_val_eq (a.symm.trans b))

private theorem block_count {xs : List Part} (one : xs.Nodup) (z : Size) :
    (xs.filter (blockAt z)).length ≤ 1 := by
  apply slot_count one
  intro p q a b
  cases p <;> try contradiction
  cases q <;> try contradiction
  simp only [blockAt,decide_eq_true_eq] at a b
  exact congrArg preflight.Part.Expr (UScalar.eq_of_val_eq (a.symm.trans b))

private theorem addressable (table : Admit.Walk.Table s.arena d) (here : p ∈ d.nodes) :
    Host.Storage.InRange s.arena p := by
  have read := table.read _ here
  obtain ⟨diagram,layout,all⟩ := table.below
  obtain ⟨_,charge⟩ := layout.charges _ (all _ here).1 none
  generalize d.children p = arcs at read
  cases read with
  | body get _ _ | level get _ _ _ | expr get _ | rows get | patterns get =>
    exact (List.getElem?_eq_some_iff.mp get).choose
  | head =>
    generalize diagram.weight _ = w at charge
    cases charge with
    | head get => exact (List.getElem?_eq_some_iff.mp get).choose

private theorem count_parts (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    {xs : List Part} (one : xs.Nodup) (all : xs ⊆ d.nodes) :
    xs.length ≤ 4*z.count + z.levels + 13 ∧
    (xs.filter bodies).length ≤ z.count + z.levels + 4 ∧
    (xs.filter (wrappers z)).length ≤ z.levels := by
  have slots : s.arena.bodies.val.length = z.top + 1 := h.bodies
  have rows : s.arena.rows.val.length = 2 := by
    simpa only [List.length_map,List.length_cons,List.length_nil] using
      congrArg List.length (show s.arena.rows.val.map (·.val) = [[],[0#usize]] from h.rows)
  have terms : s.arena.nodes.val.length ≤ z.terms + 1 := by
    rw [h.nodes,ready]; simp; split <;> omega
  refine ⟨?_,?_,?_⟩
  · have sub : xs ⊆ Host.Storage.vertices s.arena :=
      fun p mem => (Host.Storage.within _ _).mpr (addressable table (all mem))
    have cap := one.length_le_of_subset sub
    rw [Host.Storage.size,Host.Storage.cells,slots,rows,h.levels,h.patterns] at cap
    simp only [List.length_cons,List.length_nil,Size.top] at cap
    unfold Size.terms at terms
    omega
  · have cap : (xs.filter bodies).length ≤ (Host.Storage.addresses s.arena.bodies).length := by
      refine RustM4.fits (fun p j => p = .Body j) (one.filter _) ?_
        (by rintro _ _ _ _ _ rfl rfl; rfl)
      intro p mem
      obtain ⟨was,b⟩ := List.mem_filter.mp mem
      have valid := addressable table (all was)
      cases p <;> try contradiction
      exact ⟨_,(Host.Storage.covered _ _).mpr valid,rfl⟩
    simp only [Host.Storage.addresses,List.length_ofFn,slots,Size.top] at cap
    omega
  rw [←List.length_range (n := z.levels)]
  refine RustM4.fits (fun p k => ∃ j : graph.Instance, p = .Body j ∧ j.val = 3+z.count+k)
    (one.filter _) ?_ ?_
  · intro p mem
    have test := (List.mem_filter.mp mem).2
    cases p <;> try contradiction
    case Body j =>
      have test' : 2 + z.count < j.val ∧ j.val < z.top := of_decide_eq_true test
      unfold Size.top at test'
      exact ⟨j.val-(3+z.count),List.mem_range.mpr (by omega),j,rfl,by omega⟩
  rintro p _ q _ k ⟨i,rfl,eq⟩ ⟨j,rfl,eq'⟩
  exact congrArg preflight.Part.Body (UScalar.eq_of_val_eq (eq.trans eq'.symm))

private theorem totals (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    {xs : List Part} (all : xs ⊆ d.nodes) :
    (xs.map (work z d)).sum + xs.length + 351 * (xs.flatMap (destinations d)).length ≤
        (xs.map (upperW z)).sum ∧
    (xs.map (space z)).sum + 32 * (xs.flatMap (destinations d)).length ≤
        (xs.map (upperB z)).sum := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := pointwise h table (all List.mem_cons_self)
    have rest := ih (fun _ mem => all (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append,
      destinations,List.length_map,cpu,heap] at rest a b ⊢
    omega

private theorem budget_arithmetic (z : Size) (units : Nat)
    (low : 9*z.count + 5*z.levels + 2*z.uses + 13 ≤ units) :
    704*(4*z.count+z.levels+13) + (z.count+z.levels+4)*351 + z.levels*942 + z.count +
      352*(z.count+1) + (7351*z.uses + 2*z.count + 702) + 351 ≤
        min Usize.max (units * 1024 + 16384) := by
  apply le_min
  · apply le_trans _ RustM3.Driver.platform
    have := z.limits
    omega
  have dom := z.domain
  unfold Family at dom
  omega

theorem allowance (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    {xs : List Part} (one : xs.Nodup) (all : xs ⊆ d.nodes)
    {m : Meter} (clock : InitialMeter s.arena m) :
    Fuel m ((xs.map (work z d)).sum + (351 * (xs.flatMap (destinations d)).length + xs.length + 351))
      ((xs.map (space z)).sum + (32 * (xs.flatMap (destinations d)).length + 32)) := by
  obtain ⟨parts,bs,ls⟩ := count_parts h table one all
  have total := totals h table all
  have bound := upper_sum z xs
  have top := scope_count one z.top
  have inner := scope_count one (2+z.count)
  have blk := block_count one z
  have cheap {x : Nat} (le : x ≤ 1) (k : Nat) : x*k ≤ k := by
    simpa using Nat.mul_le_mul_right k le
  have ow := cheap top (7351*z.uses + 2*z.count + 702)
  have ob := cheap top (32*(z.uses+2))
  have iw := cheap inner (352*(z.count+1))
  have ib := cheap inner (32*(z.count+1))
  have xw := cheap blk z.count
  have c := z.limits
  have low : 9*z.count + 5*z.levels + 2*z.uses + 13 ≤ nodeUnits s.arena + linkUnits s.arena := by
    simp only [nodeUnits,linkUnits,h.nodes,h.bodies,h.members,h.patterns,List.length_cons,
      List.length_nil,ready,Size.top,Size.terms,Size.links_eq]
    split_ifs <;> omega
  have small := h.size
  obtain ⟨start,store⟩ := clock.empty
  refine ⟨by rw [clock.source]; split <;> first | rfl | omega,clock.scope,?_,?_⟩
  · rw [start,clock.work]
    have weights := bound.1
    have bill := total.1
    clear total bound ob ib top inner blk
    have paid : (xs.map (upperW z)).sum + 351 ≤
        704*(4*z.count+z.levels+13) + (z.count+z.levels+4)*351 + z.levels*942 + z.count +
          352*(z.count+1) + (7351*z.uses + 2*z.count + 702) + 351 := by omega
    refine le_trans ?_ (paid.trans (budget_arithmetic z _ low))
    rw [Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc, Nat.add_right_comm _ (351 * _)]
    exact Nat.add_le_add_right bill _
  rw [store,clock.storage]
  have weights := bound.2
  have bill := total.2
  clear total bound ow iw xw
  have xb := cheap blk 876
  omega

end RustM4.HostRules.DottedAdmission
