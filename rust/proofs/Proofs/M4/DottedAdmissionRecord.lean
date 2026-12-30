import Proofs.M4.DottedAdmissionLayout

/-! Transfer the ordinal constraints to the real host graph via the
builder's recorded appends. Earlier scopes retain their own member slots. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

variable {z : Size} {s t : host.Submission} {ws : List Write} {m : Mark}

def Holds (ps : List graph.Property) (x : Nat × Nat) (k : graph.Member) : Prop :=
  ∃ p, ps[k.val]? = some p ∧ p.name.val = x.1 ∧ p.body.val = x.2

structure BodyAt (z : Size) (ps : List graph.Property) (i : Nat) (b : graph.Algorithm) : Prop where
  stamp : b.identity.val = i + 1
  parent : b.parent = none
  opens : b.opens.val = 0
  args : b.parameters.val = 0
  out : b.output.val ≤ 1
  arms : b.arms.val = []
  kind : b.kind = .Written ∨ ∃ n, b.kind = .Alias n true false ∧ AliasAt z i n.val
  fields : ∃ xs, Group z i xs ∧ List.Forall₂ (Holds ps) xs b.properties.val

def ValidProperty (z : Size) (p : graph.Property) : Prop :=
  0 < p.name.val ∧ p.name.val < z.words ∧ (p.name.val = 1 → p.body.val = 0) ∧
    p.body.val ≤ z.top ∧ p.site = none ∧ ∀ k < z.count, p.name.val ≠ 4 + 2*k

def Indexed {α : Type} (P : Nat → α → Prop) (xs : List α) :=
  ∀ i x, xs[i]? = some x → P i x

structure Chart (z : Size) (ws : List Write) (m : Mark) (s : host.Submission) : Prop where
  valid : s.invalid = false
  parents : s.parents.val = []
  levels : s.arena.levels.val = []
  links : s.arena.links.val = []
  patterns : s.arena.patterns.val = [alloc.vec.Vec.new _]
  rows : s.arena.rows.val.map (·.val) = if m.rows then [[],[0#usize]] else [[]]
  nodes : s.arena.nodes.val.length = m.nodes
  bodies : s.arena.bodies.val.length = m.bodies
  members : s.arena.members.val.length = m.members
  names : ∀ a, Write.word a ∈ ws → ∃ k, Words.Spells s.arena.names k (.text (RustM2.Encoding.units a))
  terms : Indexed (fun i (e : graph.Expression) => NodeAt z i e.term ∧ e.site = none) s.arena.nodes.val
  scopes : Indexed (BodyAt z s.arena.members.val) s.arena.bodies.val
  table : ∀ p ∈ s.arena.members.val, ValidProperty z p
  access : ∀ a ∈ s.access.val, a = .Exported

theorem snoc {α : Type} {P : Nat → α → Prop} {xs : List α} {x}
    (prev : Indexed P xs) (last : P xs.length x) : Indexed P (xs ++ [x]) := by
  intro i y h
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at h
    exact prev i y h
  rw [List.getElem?_append_right (by omega)] at h
  cases eq : i - xs.length with
  | zero =>
    rw [eq] at h
    cases Option.some.inj h
    rwa [show i = xs.length by omega]
  | succ => simp [eq] at h

theorem BodyAt.extend {xs ys : List graph.Property} {i b} (prev : BodyAt z xs i b) :
    BodyAt z (xs ++ ys) i b := by
  obtain ⟨ds,g,h⟩ := prev.fields
  refine { prev with fields := ⟨ds,g,h.imp ?_⟩ }
  rintro p k ⟨v,get,info⟩
  exact ⟨v,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get],info⟩

private theorem positions {xs ds ids} (pairs : List.Forall₂ row xs ds) (id : Usize)
    (ps : List graph.Property)
    (range : List.map (fun k : graph.Member => k.val) ids = List.range' ps.length ds.length) :
    List.Forall₂ (Holds (ps ++ ds.map (Host.Registration.property id))) xs ids := by
  induction pairs generalizing ps ids with
  | nil =>
    have len := congrArg List.length range
    simp at len
    subst ids
    exact .nil
  | @cons x d xs ds rel _ ih =>
    cases ids with
    | nil => simp [List.range'] at range
    | cons k ks =>
      simp only [List.map_cons,List.length_cons,List.range',List.cons.injEq] at range
      constructor
      · refine ⟨Host.Registration.property id d,?_,rel.1,rel.2.1⟩
        rw [range.1,List.getElem?_append_right le_rfl,Nat.sub_self]
        rfl
      have h := ih (ps ++ [Host.Registration.property id d]) (ids := ks)
        (by simpa only [List.length_append,List.length_cons,List.length_nil] using range.2)
      simpa only [List.append_assoc,List.cons_append,List.nil_append,List.map_cons] using h

namespace Chart

theorem first (h : Blank s) : Chart z [] initial s :=
  ⟨h.valid,h.parents,h.levels,h.links,h.patterns,by rw [h.rows]; rfl,
    by rw [h.nodes]; rfl,by rw [h.declarations]; rfl,by rw [h.members]; rfl,
    by simp,by simp [Indexed,h.nodes],by simp [Indexed,h.declarations],
    by simp [h.members],by simp [h.access]⟩

theorem word (h : Chart z ws m s) {a q k} (matchAt : matchesWrite (.word a) q)
    (run : Preserved s q k t) : Chart z (ws ++ [.word a]) m t := by
  cases q <;> try contradiction
  obtain ⟨frame,emb,spell,_⟩ := run
  rw [frame]
  refine ⟨h.valid,h.parents,h.levels,h.links,h.patterns,h.rows,h.nodes,h.bodies,h.members,?_,
    h.terms,h.scopes,h.table,h.access⟩
  intro b mem
  rcases List.mem_append.mp mem with prev|last
  · obtain ⟨j,was⟩ := h.names b prev
    exact ⟨j,emb _ _ was⟩
  cases Write.word.inj (List.mem_singleton.mp last)
  unfold matchesWrite at matchAt
  rw [matchAt] at spell
  exact ⟨k,spell⟩

theorem rowsStep (h : Chart z ws m s) {q k} (matchAt : matchesWrite .rows q)
    (run : Preserved s q k t) (firstRow : m.rows = false) :
    Chart z (ws ++ [.rows]) {m with rows := true} t := by
  cases q <;> try contradiction
  obtain ⟨frame,_,rows⟩ := run
  rw [frame]
  refine ⟨h.valid,h.parents,h.levels,h.links,h.patterns,?_,h.nodes,h.bodies,h.members,?_,
    h.terms,h.scopes,h.table,h.access⟩
  · unfold matchesWrite at matchAt
    simp [rows,h.rows,firstRow,matchAt]
  intro a mem
  exact h.names a (by simpa using mem)

theorem term (h : Chart z ws m s) {w e k} (matchAt : matchesWrite w (.expression e none))
    (run : Preserved s (.expression e none) k t)
    (pos : ∀ j, NodeAt z m.nodes (written j e)) :
    Chart z (ws ++ [w]) {m with nodes := m.nodes + 1} t := by
  obtain ⟨frame,_,links,nodes⟩ := run
  have kept : t.arena.links = s.arena.links := by
    cases e <;> try exact links
    cases w <;> contradiction
  rw [frame,kept]
  refine ⟨h.valid,h.parents,h.levels,h.links,h.patterns,h.rows,?_,h.bodies,h.members,?_,
    ?_,h.scopes,h.table,h.access⟩
  · simp [nodes,h.nodes]
  · intro a mem
    rcases List.mem_append.mp mem with prev|last
    · exact h.names _ prev
    obtain rfl := List.mem_singleton.mp last
    contradiction
  dsimp only
  rw [nodes]
  apply snoc h.terms
  exact ⟨h.nodes.symm ▸ pos _,rfl⟩

private theorem pair_at {α β} {R : α → β → Prop} {xs ys} {b : β}
    (pairs : List.Forall₂ R xs ys) (mem : b ∈ ys) : ∃ a ∈ xs, R a b := by
  induction pairs with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨x,hx,rel⟩ := ih tail
    exact ⟨x,List.mem_cons_of_mem _ hx,rel⟩

theorem scope (h : Chart z ws m s) {a id xs k w}
    (fresh : ∀ b, w ≠ Write.word b)
    (run : Algorithm s t k a) (matchAt : scopeOf a id xs)
    (stamp : id = m.bodies + 1) (group : Group z m.bodies xs)
    (rule : (∃ o : graph.Rows, a.body = .User 0#usize true o ∧ o.val ≤ 1) ∨
      ∃ n, a.body = .Alias n true ∧ AliasAt z m.bodies n.val) :
    Chart z (ws ++ [w]) {m with bodies := m.bodies + 1, members := m.members + xs.length} t := by
  obtain ⟨ident,parent,opens,ds⟩ := matchAt
  obtain ⟨ids,arms,bs,range,empty⟩ := run.body
  have asBefore : invalid s a = false := by
    rcases rule with ⟨_,kind,_⟩|⟨_,kind,_⟩ <;> simp only [invalid,kind,h.valid]
  have next : BodyAt z t.arena.members.val m.bodies (payload a ids arms) := by
    have slots : List.Forall₂ (Holds t.arena.members.val) xs ids.val := by
      rw [run.declarations]
      exact positions ds k _ range
    rcases rule with ⟨o,kind,le⟩|⟨n,kind,pos⟩
    · simp only [payload,kind,branches,↓reduceIte] at empty ⊢
      exact ⟨ident.trans stamp,parent,opens,rfl,le,empty,.inl rfl,_,group,slots⟩
    simp only [payload,kind,branches] at empty ⊢
    exact ⟨ident.trans stamp,parent,opens,rfl,by change 0 ≤ 1; decide,empty,.inr ⟨n,rfl,pos⟩,_,group,slots⟩
  have body : Indexed (BodyAt z t.arena.members.val) t.arena.bodies.val := by
    rw [bs]
    apply snoc
    · rw [run.declarations]
      exact fun i b get => (h.scopes i b get).extend
    rwa [h.bodies]
  have table : ∀ p ∈ t.arena.members.val, ValidProperty z p := by
    intro p mem
    rw [run.declarations] at mem
    rcases List.mem_append.mp mem with prev|last
    · exact h.table _ prev
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp last
    obtain ⟨x,hx,key,value,_,_,span⟩ := pair_at ds hd
    obtain ⟨pos,lt,zkey,bound,_,_,avoid⟩ := group.links _ hx
    simp only [ValidProperty,Host.Registration.property,key,value,span,Option.map_none]
    exact ⟨pos,lt,zkey,bound,trivial,avoid⟩
  have access : ∀ b ∈ t.access.val, b = .Exported := by
    intro b mem
    rw [run.access] at mem
    rcases List.mem_append.mp mem with prev|last
    · exact h.access _ prev
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp last
    obtain ⟨_,_,_,_,_,acc,_⟩ := pair_at ds hd
    exact acc
  rw [run.outer,run.frame]
  refine ⟨asBefore,h.parents,h.levels,h.links,h.patterns,h.rows,h.nodes,?_,?_,?_,
    h.terms,body,table,access⟩
  · simp [bs,h.bodies]
  · simp [run.declarations,h.members,ds.length_eq]
  intro b mem
  rcases List.mem_append.mp mem with prev|last
  · exact h.names _ prev
  exact (fresh b (List.mem_singleton.mp last).symm).elim

theorem advance (h : Chart z ws m s) {q k w n} (slot : Slot z m w n)
    (matchAt : matchesWrite w q) (run : Preserved s q k t) :
    Chart z (ws ++ [w]) n t := by
  cases slot with
  | «name» => exact h.word matchAt run
  | rows first => exact h.rowsStep matchAt run first
  | expr pos shaped =>
    obtain ⟨e,rfl⟩ := shaped q matchAt
    exact h.term matchAt run (fun j => pos e j matchAt)
  | user stamp le group =>
    cases q <;> try contradiction
    obtain ⟨p,o,eq,kind⟩ := matchAt
    exact h.scope (fun _ x => by cases x) run p stamp group (.inl ⟨o,kind,eq.symm ▸ le⟩)
  | ref stamp target =>
    cases q <;> try contradiction
    obtain ⟨p,n,eq,kind⟩ := matchAt
    exact h.scope (fun _ x => by cases x) run p stamp (Group.empty _ _)
      (.inr ⟨n,kind,eq.symm ▸ target⟩)

theorem of_record {qs ids} (script : Script z ws m) (pairs : List.Forall₂ matchesWrite ws qs)
    (record : Record qs ids s) : Chart z ws m s := by
  induction script generalizing qs ids s with
  | begin =>
    cases pairs
    generalize eq : ([] : List Request) = qs at record
    cases record with
    | initial blank => exact first blank
    | next => simp at eq
  | @add ws m w n _ slot ih =>
    have rev := List.rel_reverse pairs
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
    cases record with
    | initial => cases rev
    | @next qs ids s q k t prev run =>
      rw [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
      cases rev with
      | cons matchAt rest =>
        exact (ih (List.forall₂_reverse_iff.mp rest) prev).advance slot matchAt run

end Chart

end RustM4.HostRules.DottedAdmission
