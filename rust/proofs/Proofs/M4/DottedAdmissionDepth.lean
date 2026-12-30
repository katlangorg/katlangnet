import Proofs.M4.DottedAdmissionGraph

/-! A decreasing bound on the weighted preflight tree. Row zero can
occur many times. Its weight is zero, so its bound also tracks descent. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural

variable {z : Size} {block : Bool} {s : host.Submission} {d : Diagram}

def need (z : Size) : Part → Nat
  | .Body i => z.height i.val
  | .Expr i => if i.val = z.terms then 300 else if 1 < i.val ∧ i.val % 3 = 1 then 4 else 1
  | .Rows _ _ => 2
  | _ => 1

def normal : Part → Prop
  | .Rows _ true | .Level _ | .Head _ => False
  | _ => True

def Fits (z : Size) (p : Part) (fee : Nat) (arcs : List Arc) : Prop :=
  fee ≤ need z p ∧ ∀ a ∈ arcs, normal a.part ∧ need z a.part < need z p ∧
    fee + need z a.part ≤ need z p

private theorem node_fits {n : graph.Node} {term xs} (pos : NodeAt z n.val term)
    (read : Ownership.children s.arena term = some xs) :
    Fits z (.Expr n) (frames .Evaluation term) (termEdges term xs) := by
  have high := z.topHeight
  generalize eq : n.val = j at pos
  cases pos with
  | literal | readZ | receiver | fallback =>
    simp [Ownership.children] at read
    subst xs
    simp [Fits,termEdges,frames,need]
    split_ifs <;> omega
  | @dot i r m f lt rx _ fb =>
    simp only [Fits,termEdges,Option.toList_none,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
      frames,List.length_nil,Nat.add_zero,need,eq]
    have bounds : 4 + 3*i < z.terms := by unfold Size.terms; omega
    constructor
    · split_ifs <;> omega
    intro a ha
    rcases ha with rfl|rfl <;> simp only [rowEdge,bare,normal,true_and] <;>
      split_ifs <;> omega
  | block atTop =>
    simp only [Fits,termEdges,List.mem_singleton,frames,need,eq,↓reduceIte]
    refine ⟨by decide,?_⟩
    rintro a rfl
    simp only [bare,normal,atTop,true_and]
    omega

private theorem descend {i : Nat} {b : graph.Algorithm} {arcs}
    (info : BodyAt z s.arena.members.val i b)
    (pairs : List.Forall₂ (memberEdge s.arena) b.properties.val arcs) :
    ∀ a ∈ arcs, ∃ j, a.part = .Body j ∧ z.height j.val < z.height i := by
  obtain ⟨xs,group,holds⟩ := info.fields
  have links := group.links
  generalize b.properties.val = ms at pairs holds
  clear group
  induction holds generalizing arcs with
  | nil => cases pairs; simp
  | @cons x k xs ms h _ ih =>
    cases pairs with
    | cons rel rest =>
      intro a mem
      rcases List.mem_cons.mp mem with rfl|tail
      · obtain ⟨p,get,_,value⟩ := h
        obtain ⟨q,b',get',_,eq⟩ := rel
        rw [get] at get'
        cases get'
        refine ⟨p.body,by rw [eq],?_⟩
        rw [value]
        exact (links x List.mem_cons_self).2.2.2.2.2.1
      exact ih (fun y hy => links y (List.mem_cons_of_mem _ hy)) rest a tail

private theorem body_fits {i : graph.Instance} {b : graph.Algorithm} {arcs}
    (info : BodyAt z s.arena.members.val i.val b)
    (pairs : List.Forall₂ (memberEdge s.arena) b.properties.val arcs) :
    Fits z (.Body i) 1 (bodyEdges b arcs false) := by
  have low : 5 ≤ z.height i.val := by unfold Size.height; omega
  refine ⟨le_trans (by decide : 1 ≤ 5) low,?_⟩
  intro a mem
  simp only [bodyEdges,parents,info.parent,Option.toList_none,List.map_nil,Bool.false_eq_true,
    ↓reduceIte,List.nil_append,contents,List.mem_cons,List.mem_append] at mem
  rcases mem with rfl|prop|tail
  · simp only [bare,normal,need,true_and]; omega
  · obtain ⟨j,eq,lt⟩ := descend info pairs a prop
    simp only [eq,normal,need,true_and]
    omega
  rcases info.kind with written|⟨n,kind,pos⟩
  · simp only [Structural.payload,written,List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl|rfl <;> simp only [bare,normal,need,true_and] <;> omega
  simp only [Structural.payload,kind,List.mem_singleton] at tail
  subst a
  have small := alias_lt pos
  simp only [rowEdge,bare,normal,need,ne_of_lt small,↓reduceIte,true_and]
  split <;> omega

theorem priced (h : familyChart z block s) (layout : Layout s.arena .Evaluation d)
    {p} (here : p ∈ d.nodes) (allowed : normal p) :
    Fits z p (d.weight p) (d.edges p) ∧ spine s.arena p = false ∧ expansion s.arena p = false := by
  obtain ⟨_,charge⟩ := layout.charges _ here none
  have read : Children s.arena false p (d.edges p) := layout.arcs _ here
  generalize d.edges p = arcs at read ⊢
  generalize d.weight p = w at charge ⊢
  cases read with
  | body get pairs _ =>
    cases charge
    exact ⟨body_fits (h.scopes _ _ get) pairs,rfl,rfl⟩
  | level => cases allowed
  | @expr n e xs get args =>
    cases charge with
    | expr get' =>
      rw [get] at get'
      cases get'
      have pos := (h.terms _ _ get).1
      refine ⟨node_fits pos args,?_⟩
      simp only [spine,expansion,get,Option.any_some]
      generalize e.term = t at pos ⊢
      generalize n.val = j at pos
      cases pos <;> exact ⟨rfl,rfl⟩
  | @rows r xs b get =>
    cases charge
    cases b with
    | true => cases allowed
    | false =>
      refine ⟨⟨Nat.zero_le _,?_⟩,rfl,rfl⟩
      intro a mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have key := List.mem_map_of_mem (f := fun a => a.val) (List.mem_of_getElem? get)
      rw [h.rows] at key
      change xs.val ∈ [[],[0#usize]] at key
      simp at key
      rcases key with zero|one
      · rw [zero] at hi
        cases hi
      rw [one] at hi
      obtain rfl := List.mem_singleton.mp hi
      have nz : z.terms ≠ 0 := by unfold Size.terms; omega
      simp [normal,need,rowEdge,bare,nz]
  | patterns get =>
    cases charge with
    | patterns get' =>
      rw [h.patterns] at get
      have eq := List.mem_of_getElem? get
      obtain rfl := List.mem_singleton.mp eq
      simp [Fits,need,spine,expansion]
  | head => cases allowed

theorem depth (h : familyChart z block s) (layout : Layout s.arena .Evaluation d)
    {p : Part} (here : p ∈ d.nodes) (allowed : normal p) {k : Nat} (enough : need z p ≤ k) :
    Structural.Below d p k := by
  generalize eq : need z p = n
  induction n using Nat.strong_induction_on generalizing p k with
  | ind n ih =>
    obtain ⟨⟨fee,children⟩,sp,ex⟩ := priced h layout here allowed
    have zero (a) (mem : a ∈ d.edges p) : d.extra p a.part = 0 := by
      rw [layout.bridges p here a mem]
      cases a.part <;> simp [bridge,sp,ex]
    refine .node (le_trans fee enough) (fun a mem => by rw [zero a mem,Nat.add_zero]; omega) ?_
    intro a mem
    obtain ⟨good,lt,cost⟩ := children a mem
    apply ih (need z a.part) (by omega) (layout.closed _ here _ mem) good
    · rw [zero a mem]; omega
    rfl

theorem preflight (h : familyChart z block s) (layout : Layout s.arena .Evaluation d)
    {e : host.Entry} (start : entry z.count z.depth block e) (here : Admit.start e ∈ d.nodes) :
    Structural.Below d (Admit.start e) 300 := by
  refine depth h layout here ?_ ?_
  · cases e <;> trivial
  cases e with
  | Algorithm i =>
    change z.height i.val ≤ 300
    rw [start.2]
    exact le_trans z.topHeight (by decide)
  | Expression i =>
    change need z (.Expr i) ≤ 300
    rw [need,start.2]
    simp [Size.terms]

end RustM4.HostRules.DottedAdmission
