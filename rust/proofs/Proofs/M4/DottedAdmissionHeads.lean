import Proofs.M4.DottedAdmissionRules

/-! A region can contain only the X names. The independently supplied
Z declaration always points to a non-alias. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural ParentGraph Regions

variable {z : Size} {block : Bool} {s : host.Submission} {d : Network}
  {p : Part} {n : graph.Name}

theorem alias_index (h : familyChart z block s) {i : graph.Instance} {t}
    (hit : target s.arena i = some t) : AliasAt z i.val t.val := by
  unfold target body at hit
  cases get : s.arena.bodies.val[i.val]? with
  | none => simp [get] at hit
  | some a =>
    rcases (h.scopes _ _ get).kind with w|⟨j,kind,pos⟩
    · simp [get,w] at hit
    simp [get,kind] at hit
    exact hit ▸ pos

theorem alias_name (h : familyChart z block s) (src : FromAlias s.arena n p) :
    ∃ k < z.count, n.val = 4 + 2*k ∧ ∃ i : graph.Instance, p = .Body i ∧ i.val = 2+k := by
  obtain ⟨i,t,rfl,tar,⟨j,ns,e,sp,get,read⟩,needs⟩ := src
  have pos := alias_index h tar
  have len : s.arena.nodes.val.length = z.terms + (if block then 1 else 0) := h.nodes
  have small := alias_lt pos
  let a := s.arena.nodes.val[t.val]'(by omega)
  have atT : s.arena.nodes.val[t.val]? = some a := List.getElem?_eq_getElem _
  have shape := (h.terms _ _ atT).1
  generalize tm : a.term = v at shape
  generalize eq : t.val = k at shape
  cases shape with
  | literal | receiver | fallback | block =>
    rcases pos with ⟨_,x⟩|⟨b,lt,_,x⟩ <;> unfold Size.terms at small <;>
      try unfold Size.terms at eq
    all_goals omega
  | @readZ key one =>
    have same := spine_same sp (.head atT (by simp [tm]))
    rw [same.1] at get
    rw [Option.some.inj (get.symm.trans atT)] at read
    rw [←graph.Term.Read.inj (read.symm.trans tm)] at one
    obtain ⟨prop,mem,eq',has⟩ := needs _ atT read
    have zero := (h.table _ mem).2.2.1 (by rw [eq']; exact one)
    obtain ⟨u,hit⟩ := Option.isSome_iff_exists.mp has
    have impossible := alias_index h hit
    unfold AliasAt at impossible
    omega
  | @dot b r m f lt rx _ _ =>
    let x := s.arena.nodes.val[r.val]'(by unfold Size.terms at len; omega)
    have gr : s.arena.nodes.val[r.val]? = some x := List.getElem?_eq_getElem _
    have atR := (h.terms _ _ gr).1
    generalize form : x.term = v at atR
    generalize ir : r.val = j' at atR
    cases atR with
    | receiver _ ky =>
      have path : Spine s.arena t r [m] := .dot atT tm (.head gr (by simp [form]))
      rw [(spine_same sp path).1] at get
      rw [Option.some.inj (get.symm.trans gr)] at read
      rw [←graph.Term.Read.inj (read.symm.trans form)] at ky
      rcases pos with ⟨_,bad⟩|⟨k',_,idx,node⟩
      · omega
      exact ⟨b,lt,by omega,i,rfl,by omega⟩
    | block => unfold Size.terms at ir; omega
    | _ => omega

theorem unbound (h : familyChart z block s) {root} (used : Used s.arena d root n)
    (prop) (mem : prop ∈ s.arena.members.val) : prop.name ≠ n := by
  obtain ⟨_,_,_,src⟩ := used
  obtain ⟨k,lt,eq,_⟩ := alias_name h src
  intro same
  exact (h.table _ mem).2.2.2.2.2 k lt (by rw [same,eq])

def capacity (z : Size) : Part → Nat
  | .Body i => if i.val < 2 + z.count then 1 else z.count
  | .Expr i => if i.val = z.terms then z.count else 0
  | _ => 0

private theorem capacity_sources (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    (here : p ∈ d.nodes) (src : External s.arena d n p) :
    ∃ k < z.count, n.val = 4 + 2*k ∧
      ((∃ i : graph.Node, p = .Expr i ∧ i.val = z.terms) ∨
       (∃ i : graph.Instance, p = .Body i ∧ (i.val < 2 + z.count → i.val = 2+k))) := by
  induction src with
  | direct _ _ src =>
    obtain ⟨k,lt,eq,i,rfl,atI⟩ := alias_name h src
    exact ⟨k,lt,eq,.inr ⟨i,rfl,fun _ => atI⟩⟩
  | @childHead p a _ _ mem _ ih =>
    obtain ⟨k,lt,eq,lower⟩ := ih (table.closed _ here a mem)
    refine ⟨k,lt,eq,?_⟩
    have es := table.read _ here
    generalize d.children p = arcs at es mem
    cases es with
    | @body i b edges get pairs _ =>
      refine .inr ⟨i,rfl,?_⟩
      intro small
      obtain ⟨xs,g,rel⟩ := (h.scopes _ _ get).fields
      have bound := g.bound
      rw [width,ite_eq_left small] at bound
      have empty : edges = [] := List.length_eq_zero_iff.mp
        (by have := rel.length_eq.trans pairs.length_eq; omega)
      have info := h.scopes _ _ get
      rcases info.kind with w|⟨t,kind,pos⟩
      · simp [bodyEdges,Structural.parents,info.parent,contents,empty,Structural.payload,w] at mem
        rcases mem with rfl|rfl|rfl <;> simp [bare] at lower
      simp [bodyEdges,Structural.parents,info.parent,contents,empty,Structural.payload,kind] at mem
      rcases mem with rfl|rfl
      · simp [bare] at lower
      simp [rowEdge,bare] at lower
      have := alias_lt pos
      omega
    | level get _ _ _ => simp [h.levels] at get
    | @expr i e _ get args =>
      have pos := (h.terms _ _ get).1
      generalize tm : e.term = t at pos
      generalize eq' : i.val = j at pos
      cases pos with
      | block => exact .inl ⟨i,rfl,eq'⟩
      | dot lt rx _ fb =>
        simp [termEdges,tm] at mem
        rcases mem with rfl|rfl <;> simp [rowEdge,bare] at lower <;>
          unfold Size.terms at lower <;> omega
      | _ =>
        simp [tm,Ownership.children] at args
        simp [tm,termEdges,args] at mem
    | rows get =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have key := List.mem_map_of_mem (f := fun a => a.val) (List.mem_of_getElem? get)
      rw [h.rows] at key
      change _ ∈ [[],[0#usize]] at key
      simp at key
      rcases key with zero|one
      · rw [zero] at hi; cases hi
      rw [one] at hi
      obtain rfl := List.mem_singleton.mp hi
      simp only [rowEdge,bare,preflight.Part.Expr.injEq,reduceCtorEq] at lower
      obtain ⟨j,rfl,key'⟩ := lower.resolve_right (by simp)
      change 0 = 2 + 3*z.count at key'
      omega
    | patterns get =>
      rw [h.patterns] at get
      have eq := List.mem_singleton.mp (List.mem_of_getElem? get)
      simp [eq] at mem
    | head =>
      obtain rfl := List.mem_singleton.mp mem
      simp [bare] at lower

def keyAt (p : Part) (j : Nat) (z : Size) : Nat :=
  match p with
  | .Body i => if i.val < 2+z.count then 4+2*(i.val-2) else 4+2*j
  | _ => 4+2*j

theorem external_length (h : familyChart z block s) (table : Admit.Walk.Table s.arena d)
    (here : p ∈ d.nodes) {ns : List graph.Name} (one : ns.Nodup)
    (all : ∀ n ∈ ns, External s.arena d n p) : ns.length ≤ capacity z p := by
  rw [← List.length_range (n := capacity z p)]
  refine RustM4.fits (fun n j => n.val = keyAt p j z) one ?_ ?_
  · intro a ha
    obtain ⟨k,lt,eq,place⟩ := capacity_sources h table here (all a ha)
    rcases place with ⟨i,rfl,top⟩|⟨i,rfl,low⟩
    · exact ⟨k,List.mem_range.mpr (by simp [capacity,top,lt]),eq⟩
    by_cases small : i.val < 2 + z.count
    · refine ⟨0,List.mem_range.mpr (by simp [capacity,small]),?_⟩
      simp only [keyAt,small,↓reduceIte]
      have := low small
      omega
    exact ⟨k,List.mem_range.mpr (by simp [capacity,small,lt]),by simp [keyAt,small,eq]⟩
  intro a _ b _ _ ha hb
  exact UScalar.eq_of_val_eq (ha.trans hb.symm)

end RustM4.HostRules.DottedAdmission
