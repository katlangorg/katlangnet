import Relations.M4.WrittenLabels
import Proofs.M4.Wiring

/-! Every entry of a class key starts with a symbol that fixes how far the
entry reaches. So two keys are equal exactly if their entries are, one by
one. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {acc : Slice host.Access} {l : Labels}

theorem apart {i j : Usize} (h : i.val ≠ j.val) : i ≠ j := fun eq => h (congrArg (·.val) eq)

theorem wire_front {p q : Option Usize} {xs ys : List Usize}
    (h : wire p ++ xs = wire q ++ ys) : p = q ∧ xs = ys := by
  cases p with
  | none =>
    cases q with
    | none => exact ⟨rfl,(List.cons.inj h).2⟩
    | some q => exact absurd (List.cons.inj h).1 (apart (by decide))
  | some p =>
    cases q with
    | none => exact absurd (List.cons.inj h).1 (apart (by decide))
    | some q =>
      simp only [wire,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
      exact ⟨congrArg some h.1,h.2⟩

theorem block_front {a b : graph.Algorithm} {xs ys : List Usize}
    (h : blockCode a ++ xs = blockCode b ++ ys) : blockCode a = blockCode b ∧ xs = ys := by
  simp only [blockCode,List.cons_append,List.cons.injEq] at h
  obtain ⟨one,two,more⟩ := h
  obtain ⟨three,last⟩ := wire_front more
  exact ⟨(wiring a b).mpr ⟨one,two,three⟩,last⟩

/-! The access of a property. -/

theorem detail_front {r s : host.Requirement} {xs ys : List Usize}
    (h : detail r ++ xs = detail s ++ ys) : r = s ∧ xs = ys := by
  obtain ⟨n,p⟩ := r
  obtain ⟨m,q⟩ := s
  simp only [detail,List.cons_append,List.cons.injEq] at h
  obtain ⟨one,more⟩ := h
  obtain ⟨two,last⟩ := wire_front more
  exact ⟨by rw [one,two],last⟩

theorem details_front {rs ss : List host.Requirement} (same : rs.length = ss.length)
    {xs ys : List Usize} (h : rs.flatMap detail ++ xs = ss.flatMap detail ++ ys) :
    rs = ss ∧ xs = ys := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => exact ⟨rfl,h⟩
    | cons => cases same
  | cons r rs ih =>
    cases ss with
    | nil => cases same
    | cons s ss =>
      rw [List.flatMap_cons,List.flatMap_cons,List.append_assoc,List.append_assoc] at h
      obtain ⟨one,more⟩ := detail_front h
      obtain ⟨two,last⟩ := ih (Nat.succ.inj same) more
      exact ⟨by rw [one,two],last⟩

/-- What the access of a property says. Empty requirements say nothing. -/
inductive Meaning where
  | exported
  | conditional
  | captured (names : List graph.Name) (owners : Option (List host.Requirement))

def owned (names : List graph.Name) : Option (List host.Requirement) → Option (List host.Requirement)
  | some ds => if ds.isEmpty && names.isEmpty then none else some ds
  | none => none

def meaning : Option host.Access → Meaning
  | some .Conditional => .conditional
  | some (.Captured names owners) => .captured names.val (owned names.val (owners.map (·.val)))
  | _ => .exported

def tail : Option (List host.Requirement) → Usize → List Usize
  | none,_ => [0#usize]
  | some ds,n => 1#usize :: n :: ds.flatMap detail

def size (owners : Option (alloc.vec.Vec host.Requirement)) : Usize :=
  (owners.map alloc.vec.Vec.len).getD 0#usize

theorem owned_size {owners : Option (alloc.vec.Vec host.Requirement)} {names : List graph.Name}
    {ds : List host.Requirement} (eq : owned names (owners.map (·.val)) = some ds) :
    (size owners).val = ds.length := by
  cases owners with
  | none => cases eq
  | some v =>
    simp only [owned,Option.map_some] at eq
    split at eq
    · cases eq
    · cases eq
      simp [size]

theorem metadata_captured (names : alloc.vec.Vec graph.Name)
    (owners : Option (alloc.vec.Vec host.Requirement)) :
    metadata (some (.Captured names owners)) =
      2#usize :: alloc.vec.Vec.len names ::
        (names.val ++ tail (owned names.val (owners.map (·.val))) (size owners)) := by
  cases owners with
  | none => simp [metadata,owned,tail]
  | some ds =>
    simp only [metadata,owned,Option.map_some,size,Option.getD_some,List.cons_append,List.nil_append]
    split <;> simp [tail]

theorem len_inj {α : Type} {v w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.len v = alloc.vec.Vec.len w) : v.val.length = w.val.length := by
  have := congrArg (·.val) h
  simpa using this

theorem access_cases (x : Option host.Access) : (metadata x = [0#usize] ∧ meaning x = .exported) ∨
    (metadata x = [1#usize] ∧ meaning x = .conditional) ∨ ∃ ns rs, x = some (.Captured ns rs) := by
  rcases x with _|_|_|⟨ns,rs⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨ns,rs,rfl⟩)

theorem tail_front {x y : Option (List host.Requirement)} {n m : Usize} {xs ys : List Usize}
    (one : ∀ ds, x = some ds → n.val = ds.length) (two : ∀ ds, y = some ds → m.val = ds.length)
    (h : tail x n ++ xs = tail y m ++ ys) : x = y ∧ xs = ys := by
  cases x with
  | none =>
    cases y with
    | none => exact ⟨rfl,(List.cons.inj h).2⟩
    | some es => exact absurd (List.cons.inj h).1 (apart (by decide))
  | some ds =>
    cases y with
    | none => exact absurd (List.cons.inj h).1 (apart (by decide))
    | some es =>
      simp only [tail,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨same,more⟩ := h
      have := one ds rfl
      rw [same,two es rfl] at this
      obtain ⟨eq,last⟩ := details_front this.symm more
      exact ⟨congrArg some eq,last⟩

theorem metadata_front {x y : Option host.Access} {xs ys : List Usize}
    (h : metadata x ++ xs = metadata y ++ ys) : meaning x = meaning y ∧ xs = ys := by
  rcases access_cases x with ⟨one,mean⟩|⟨one,mean⟩|⟨ns,rs,rfl⟩ <;>
    rcases access_cases y with ⟨two,mean'⟩|⟨two,mean'⟩|⟨ms,ss,rfl⟩
  · rw [one,two] at h
    exact ⟨mean.trans mean'.symm,(List.cons.inj h).2⟩
  · rw [one,two] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [one,metadata_captured] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [one,two] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [one,two] at h
    exact ⟨mean.trans mean'.symm,(List.cons.inj h).2⟩
  · rw [one,metadata_captured] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [two,metadata_captured] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [two,metadata_captured] at h
    exact absurd (List.cons.inj h).1 (apart (by decide))
  · rw [metadata_captured,metadata_captured] at h
    simp only [List.cons_append,List.cons.injEq,true_and,List.append_assoc] at h
    obtain ⟨len,more⟩ := h
    obtain ⟨same,more⟩ := List.append_inj more (len_inj len)
    obtain ⟨eq,last⟩ := tail_front (fun _ => owned_size) (fun _ => owned_size) more
    exact ⟨by rw [meaning,meaning,eq,same],last⟩

theorem metadata_same {x y : Option host.Access} (h : meaning x = meaning y) :
    metadata x = metadata y := by
  rcases access_cases x with ⟨one,mean⟩|⟨one,mean⟩|⟨ns,rs,rfl⟩ <;>
    rcases access_cases y with ⟨two,mean'⟩|⟨two,mean'⟩|⟨ms,ss,rfl⟩
  · rw [one,two]
  · rw [mean,mean'] at h
    cases h
  · rw [mean] at h
    cases h
  · rw [mean,mean'] at h
    cases h
  · rw [one,two]
  · rw [mean] at h
    cases h
  · rw [mean'] at h
    cases h
  · rw [mean'] at h
    cases h
  · simp only [meaning,Meaning.captured.injEq] at h
    obtain ⟨same,eq⟩ := h
    have whole : ns = ms := alloc.vec.Vec.ext _ _ same
    cases whole
    rw [metadata_captured,metadata_captured,eq]
    cases right : owned ns.val (ss.map (·.val)) with
    | none => rfl
    | some ds =>
      have : size rs = size ss :=
        UScalar.eq_of_val_eq ((owned_size (eq.trans right)).trans (owned_size right).symm)
      rw [this]

/-! The other lists of a class key. -/

theorem steps_same {xs ys : List graph.Link} :
    xs.flatMap (step l) = ys.flatMap (step l) ↔ List.Forall₂ (fun x y => step l x = step l y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [step]
  | cons x xs ih =>
    cases ys with
    | nil => simp [step]
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons,List.forall₂_cons,←ih]
      constructor
      · intro h
        exact List.append_inj h rfl
      · rintro ⟨one,two⟩
        rw [one,two]

/-- The width of a slot depends on its first symbol alone. -/
theorem slot_front {p q : graph.Pattern} {xs ys : List Usize} {ns ms : List graph.Number}
    (one : (slot l p).1 ++ xs = (slot l q).1 ++ ys) (two : (slot l p).2 ++ ns = (slot l q).2 ++ ms) :
    slot l p = slot l q ∧ xs = ys ∧ ns = ms := by
  have shape (r : graph.Pattern) : (∃ (t v : Usize), slot l r = ([t,v],[]) ∧ t ≠ 6#usize ∧ t ≠ 8#usize ∧
        t ≠ 9#usize) ∨ (∃ x, slot l r = ([6#usize],[x])) ∨ slot l r = ([8#usize],[]) ∨
        slot l r = ([9#usize],[]) := by
    obtain ⟨kind,written,origin⟩ := r
    cases kind with
    | Bind b =>
      refine .inl ⟨_,_,rfl,?_⟩
      cases b.mode <;> exact ⟨apart (by decide),apart (by decide),apart (by decide)⟩
    | Sequence | List | Unpack | Text =>
      exact .inl ⟨_,_,rfl,apart (by decide),apart (by decide),apart (by decide)⟩
    | Number x => exact .inr (.inl ⟨x,rfl⟩)
    | Boolean b => cases b <;> simp [slot]
  rcases shape p with ⟨t,v,eq,no⟩|⟨x,eq⟩|eq|eq <;> rcases shape q with ⟨u,w,eq',no'⟩|⟨y,eq'⟩|eq'|eq' <;>
    rw [eq,eq'] at one two ⊢ <;>
    simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and] at one two
  · obtain ⟨rfl,rfl,rest⟩ := one
    exact ⟨rfl,rest,two⟩
  · exact (no.1 one.1).elim
  · exact (no.2.1 one.1).elim
  · exact (no.2.2 one.1).elim
  · exact (no'.1 one.1.symm).elim
  · obtain ⟨rfl,rest⟩ := two
    exact ⟨rfl,one,rest⟩
  · exact absurd one.1 (apart (by decide))
  · exact absurd one.1 (apart (by decide))
  · exact (no'.2.1 one.1.symm).elim
  · exact absurd one.1 (apart (by decide))
  · exact ⟨rfl,one,two⟩
  · exact absurd one.1 (apart (by decide))
  · exact (no'.2.2 one.1.symm).elim
  · exact absurd one.1 (apart (by decide))
  · exact absurd one.1 (apart (by decide))
  · exact ⟨rfl,one,two⟩

theorem slot_some (p : graph.Pattern) : (slot l p).1 ≠ [] := by
  obtain ⟨kind,written,origin⟩ := p
  cases kind <;> simp [slot]

theorem slots_same {ps qs : List graph.Pattern} :
    patternFields l ps = patternFields l qs ↔ List.Forall₂ (fun p q => slot l p = slot l q) ps qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [patternFields]
    | cons q qs => simp [patternFields,slot_some]
  | cons p ps ih =>
    cases qs with
    | nil => simp [patternFields,slot_some]
    | cons q qs =>
      rw [List.forall₂_cons,←ih]
      simp only [patternFields,List.flatMap_cons,Prod.mk.injEq]
      constructor
      · rintro ⟨one,two⟩
        exact slot_front one two
      · rintro ⟨one,two,three⟩
        rw [one,two,three]
        exact ⟨rfl,rfl⟩

theorem arms_same {xs ys : List graph.Arm}
    (here : ∀ x ∈ xs, ∃ a, g.bodies.val[x.body.val]? = some a)
    (there : ∀ y ∈ ys, ∃ a, g.bodies.val[y.body.val]? = some a) :
    xs.flatMap (arm g l) = ys.flatMap (arm g l) ↔ List.Forall₂ (fun x y =>
      l 2#usize x.patterns = l 2#usize y.patterns ∧ parentage g x.body = parentage g y.body) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [arm]
  | cons x xs ih =>
    cases ys with
    | nil => simp [arm]
    | cons y ys =>
      rw [List.forall₂_cons,←ih (fun x mem => here x (List.mem_cons_of_mem _ mem))
        fun y mem => there y (List.mem_cons_of_mem _ mem)]
      obtain ⟨a,one⟩ := here x List.mem_cons_self
      obtain ⟨b,two⟩ := there y List.mem_cons_self
      simp only [List.flatMap_cons,arm,parentage,one,two,Option.toList_some,List.flatMap_nil,
        List.append_nil,List.cons_append,List.cons.injEq]
      constructor
      · rintro ⟨head,rest⟩
        obtain ⟨body,rest⟩ := block_front rest
        exact ⟨⟨head,body⟩,rest⟩
      · rintro ⟨⟨head,body⟩,rest⟩
        exact ⟨head,by rw [body,rest]⟩

/-- Two stored properties with one declaration code. -/
structure SameMember (g : graph.Graph) (acc : Slice host.Access) (m n : graph.Member)
    (p q : graph.Property) : Prop where
  title : p.name = q.name
  «public» : p.public = q.public
  access : meaning acc.val[m.val]? = meaning acc.val[n.val]?
  body : parentage g p.body = parentage g q.body

theorem flag {x y : Bool} (h : (if x then 1#usize else 0#usize) = if y then 1#usize else 0#usize) :
    x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (apart (by decide))

theorem members_same {ms ns : List graph.Member}
    (here : ∀ m ∈ ms, ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a)
    (there : ∀ n ∈ ns, ∃ p a, g.members.val[n.val]? = some p ∧ g.bodies.val[p.body.val]? = some a) :
    ms.flatMap (declaration g acc) = ns.flatMap (declaration g acc) ↔ List.Forall₂ (fun m n =>
      ∃ p q, g.members.val[m.val]? = some p ∧ g.members.val[n.val]? = some q ∧
        SameMember g acc m n p q) ms ns := by
  induction ms generalizing ns with
  | nil =>
    cases ns with
    | nil => simp
    | cons n ns =>
      obtain ⟨q,b,two,_⟩ := there n List.mem_cons_self
      simp [declaration,two]
  | cons m ms ih =>
    obtain ⟨p,a,one,first⟩ := here m List.mem_cons_self
    cases ns with
    | nil => simp [declaration,one]
    | cons n ns =>
      obtain ⟨q,b,two,second⟩ := there n List.mem_cons_self
      rw [List.forall₂_cons,←ih (fun x mem => here x (List.mem_cons_of_mem _ mem))
        fun y mem => there y (List.mem_cons_of_mem _ mem)]
      simp only [List.flatMap_cons,declaration,parentage,one,two,first,second,Option.toList_some,
        List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,List.append_assoc,
        List.cons.injEq,Option.some.injEq]
      constructor
      · rintro ⟨title,view,more⟩
        obtain ⟨access,more⟩ := metadata_front more
        obtain ⟨body,last⟩ := block_front more
        exact ⟨⟨p,q,rfl,rfl,title,flag view,access,by
          simpa [parentage,first,second] using body⟩,last⟩
      · rintro ⟨⟨_,_,rfl,rfl,same⟩,last⟩
        have body : blockCode a = blockCode b := by
          simpa [parentage,first,second] using same.body
        exact ⟨same.title,by rw [same.public],by rw [metadata_same same.access,body,last]⟩

end RustM4.Written.Keys
