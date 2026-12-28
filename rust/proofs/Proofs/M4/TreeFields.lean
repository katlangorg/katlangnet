import Proofs.M4.TreeWritten

/-! The fields of a declaration: its parameter list, its members and its
clauses. Each field of the kernel carries one label, and equal labels mean
one written field in the canonical model. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ParameterPattern Pattern)
open CoreTree (Item Agree Alike)
open Structural ParentGraph Admit.Walk
open Written.Keys (Labels Faithful parentage description slot patternFields Meaning meaning owned)

variable {g : graph.Graph} {acc : Slice host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part} {xs : List preflight.Part} {lab : Labels} {P : Prop}

/-- The groups below these patterns belong to the submission. -/
def Grouped (d : Network) (root : preflight.Part) (us : List graph.Pattern) : Prop :=
  ∀ p ∈ us, ∀ j, Patterns.child p = some j → Reached d root (.Patterns j)

theorem grouped (table : Table g d) (here : root ∈ d.nodes) {i : graph.Patterns}
    (r : Reached d root (.Patterns i)) {v : alloc.vec.Vec graph.Pattern}
    (get : g.patterns.val[i.val]? = some v) : Grouped d root v.val := by
  intro p mem j child
  have := edge_reached table here r (.patterns get) (List.mem_map.mpr ⟨p,mem,rfl⟩)
  have eq : (subgroup p).part = .Patterns j := by
    obtain ⟨kind,written,origin⟩ := p
    cases kind <;> cases child <;> rfl
  rwa [eq] at this

theorem group_label (t : Tour d [] [root] xs) (faithful : Faithful g acc xs lab)
    {i j : graph.Patterns} (one : Reached d root (.Patterns i)) (two : Reached d root (.Patterns j))
    {v w : alloc.vec.Vec graph.Pattern} (get : g.patterns.val[i.val]? = some v)
    (get' : g.patterns.val[j.val]? = some w) : lab 2#usize i = lab 2#usize j ↔
      List.Forall₂ (fun p q => slot lab p = slot lab q) v.val w.val := by
  rw [faithful 2#usize i j (.inr (.inr (.inl ⟨rfl,(t.exact _).mpr one⟩)))
    (.inr (.inr (.inl ⟨rfl,(t.exact _).mpr two⟩))),←Written.Keys.slots_same]
  simp [description,get,get']

theorem Grouped.first {p : graph.Pattern} {us : List graph.Pattern} (h : Grouped d root (p::us))
    {j : graph.Patterns} (child : Patterns.child p = some j) : Reached d root (.Patterns j) :=
  h p List.mem_cons_self j child

theorem Grouped.rest {p : graph.Pattern} {us : List graph.Pattern} (h : Grouped d root (p::us)) :
    Grouped d root us := fun q mem => h q (List.mem_cons_of_mem _ mem)

theorem parameters_same (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names)
    {us vs : List graph.Pattern} {ps qs : List ParameterPattern} (one : Parameters g word us ps) :
    Parameters g word vs qs → Grouped d root us → Grouped d root vs →
      (List.Forall₂ (fun p q => slot lab p = slot lab q) us vs ↔ ps = qs) := by
  induction one generalizing vs qs with
  | nil =>
    intro two _ _
    cases two <;> simp
  | @capture p b us ps kind _ worded _ ih =>
    intro two left right
    cases two with
    | nil => simp
    | @capture q c vs qs kind' _ worded' rest =>
      rw [List.forall₂_cons,List.cons.injEq,ih rest left.rest right.rest]
      refine and_congr_left fun _ => ?_
      rw [ParameterPattern.capture.injEq,KatLang.CallableParameter.mk.injEq,word_eq names worded worded']
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true]
      refine and_comm.trans (and_congr_right fun _ => ?_)
      cases b.mode <;> cases c.mode <;> simp [mode]
    | sequence kind' | list kind' | unpacking kind' =>
      simp only [List.forall₂_cons,List.cons.injEq,reduceCtorEq,false_and,iff_false,not_and]
      intro eq
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true] at eq
      revert eq
      cases b.mode <;> exact fun eq => by cases eq.1
  | @sequence p j v bs us ps kind get _ _ inner ih =>
    intro two left right
    cases two with
    | nil => simp
    | @sequence q j' v' bs' vs qs kind' get' items rest =>
      have child : Patterns.child p = some j := by simp [Patterns.child,kind]
      have child' : Patterns.child q = some j' := by simp [Patterns.child,kind']
      have r := left.first child
      have r' := right.first child'
      rw [List.forall₂_cons,List.cons.injEq,ih rest left.rest right.rest,
        ParameterPattern.sequenceValue.injEq,
        ←inner items (grouped table here r get) (grouped table here r' get'),
        ←group_label t faithful r r' get get']
      simp [slot,kind,kind']
    | capture kind' =>
      simp only [List.forall₂_cons,List.cons.injEq,reduceCtorEq,false_and,iff_false,not_and]
      intro eq
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true] at eq
      revert eq
      rename_i c _ _ _ _ _
      cases c.mode <;> exact fun eq => by cases eq.1
    | list kind' | unpacking kind' => simp [slot,kind,kind']
  | @list p j v bs us ps kind get _ _ inner ih =>
    intro two left right
    cases two with
    | nil => simp
    | @list q j' v' bs' vs qs kind' get' items rest =>
      have child : Patterns.child p = some j := by simp [Patterns.child,kind]
      have child' : Patterns.child q = some j' := by simp [Patterns.child,kind']
      have r := left.first child
      have r' := right.first child'
      rw [List.forall₂_cons,List.cons.injEq,ih rest left.rest right.rest,
        ParameterPattern.listValue.injEq,
        ←inner items (grouped table here r get) (grouped table here r' get'),
        ←group_label t faithful r r' get get']
      simp [slot,kind,kind']
    | capture kind' =>
      simp only [List.forall₂_cons,List.cons.injEq,reduceCtorEq,false_and,iff_false,not_and]
      intro eq
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true] at eq
      revert eq
      rename_i c _ _ _ _ _
      cases c.mode <;> exact fun eq => by cases eq.1
    | sequence kind' | unpacking kind' => simp [slot,kind,kind']
  | @unpacking p j v bs us ps kind get _ _ inner ih =>
    intro two left right
    cases two with
    | nil => simp
    | @unpacking q j' v' bs' vs qs kind' get' items rest =>
      have child : Patterns.child p = some j := by simp [Patterns.child,kind]
      have child' : Patterns.child q = some j' := by simp [Patterns.child,kind']
      have r := left.first child
      have r' := right.first child'
      rw [List.forall₂_cons,List.cons.injEq,ih rest left.rest right.rest,
        ParameterPattern.unpacking.injEq,
        ←inner items (grouped table here r get) (grouped table here r' get'),
        ←group_label t faithful r r' get get']
      simp [slot,kind,kind']
    | capture kind' =>
      simp only [List.forall₂_cons,List.cons.injEq,reduceCtorEq,false_and,iff_false,not_and]
      intro eq
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true] at eq
      revert eq
      rename_i c _ _ _ _ _
      cases c.mode <;> exact fun eq => by cases eq.1
    | sequence kind' | list kind' => simp [slot,kind,kind']

/-! Clause heads. -/

/-- These patterns are stored, and their groups belong to the submission. -/
structure Housed (g : graph.Graph) (d : Network) (root : preflight.Part) (us : List graph.Pattern) :
    Prop where
  groups : Grouped d root us
  stored : ∀ p ∈ us, ∃ ps ∈ g.patterns.val, p ∈ ps.val

theorem housed (table : Table g d) (here : root ∈ d.nodes) {i : graph.Patterns}
    (r : Reached d root (.Patterns i)) {v : alloc.vec.Vec graph.Pattern}
    (get : g.patterns.val[i.val]? = some v) : Housed g d root v.val :=
  ⟨grouped table here r get,fun _ mem => ⟨v,List.mem_of_getElem? get,mem⟩⟩

theorem Housed.rest {p : graph.Pattern} {us : List graph.Pattern} (h : Housed g d root (p::us)) :
    Housed g d root us :=
  ⟨h.groups.rest,fun q mem => h.stored q (List.mem_cons_of_mem _ mem)⟩

/-- The constructor behind the first symbol of an argument pattern. -/
def unslot (c : Nat) : Nat :=
  (match c with
    | 0 | 1 => Pattern.bind "" false
    | 3 => .sequenceValue []
    | 4 => .listValue []
    | 6 => .litInt 0
    | 7 => .litString ""
    | _ => .litBool true).ctorIdx

theorem argument_shape {p : graph.Pattern} {us : List graph.Pattern} {x : Pattern}
    {ps : List Pattern} (h : Arguments g word (p::us) (x::ps)) :
    ∃ c rest, (slot lab p).1 = c :: rest ∧ unslot c.val = x.ctorIdx := by
  cases h with
  | @bind _ b c _ _ kind _ mode =>
    cases c with
    | false => exact ⟨0#usize,[b.name],by simp [slot,kind,mode],by simp [unslot]; rfl⟩
    | true => exact ⟨1#usize,[b.name],by simp [slot,kind,mode],by simp [unslot]; rfl⟩
  | @bool _ b _ _ kind =>
    cases b with
    | false => exact ⟨9#usize,[],by simp [slot,kind],by simp [unslot]; rfl⟩
    | true => exact ⟨8#usize,[],by simp [slot,kind],by simp [unslot]⟩
  | integer kind => exact ⟨6#usize,[],by simp [slot,kind],by simp [unslot]; rfl⟩
  | @string _ n _ _ kind => exact ⟨7#usize,[n],by simp [slot,kind],by simp [unslot]; rfl⟩
  | @sequence _ i _ _ _ _ kind => exact ⟨3#usize,[lab 2#usize i],by simp [slot,kind],by simp [unslot]; rfl⟩
  | @list _ i _ _ _ _ kind => exact ⟨4#usize,[lab 2#usize i],by simp [slot,kind],by simp [unslot]; rfl⟩

theorem arguments_mirror (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    {us vs : List graph.Pattern} {ps qs : List Pattern} (one : Arguments g word us ps) :
    Arguments g word vs qs → Housed g d root us → Housed g d root vs →
      Mirror P (List.Forall₂ (fun p q => slot lab p = slot lab q) us vs) (ps = qs) := by
  have mismatch {p q : graph.Pattern} {us vs : List graph.Pattern} {x y : Pattern}
      {ps qs : List Pattern} (one : Arguments g word (p::us) (x::ps))
      (two : Arguments g word (q::vs) (y::qs)) (shape : x.ctorIdx ≠ y.ctorIdx) :
      Mirror P (List.Forall₂ (fun p q => slot lab p = slot lab q) (p::us) (q::vs))
        (x::ps = y::qs) := by
    refine ⟨fun eq => (shape ?_).elim,fun _ eq => (shape ?_).elim⟩
    · obtain ⟨same,_⟩ := List.forall₂_cons.mp eq
      obtain ⟨c,_,left,mark⟩ := argument_shape (lab := lab) one
      obtain ⟨c',_,right,mark'⟩ := argument_shape (lab := lab) two
      rw [same,right] at left
      rw [←mark,←mark',(List.cons.inj left).1]
    · rw [(List.cons.inj eq).1]
  have pair {p q : graph.Pattern} {us vs : List graph.Pattern} {x y : Pattern}
      {ps qs : List Pattern} (first : Mirror P (slot lab p = slot lab q) (x = y))
      (rest : Mirror P (List.Forall₂ (fun p q => slot lab p = slot lab q) us vs) (ps = qs)) :
      Mirror P (List.Forall₂ (fun p q => slot lab p = slot lab q) (p::us) (q::vs))
        (x::ps = y::qs) :=
    (first.and rest).of List.forall₂_cons (by rw [List.cons.injEq])
  induction one generalizing vs qs with
  | nil =>
    intro two _ _
    cases two <;> refine .exact ?_ <;> simp
  | @bind p b c us ps kind hole mode worded rest ih =>
    intro two left right
    have whole := Arguments.bind (g := g) (word := word) kind hole mode worded rest
    cases two with
    | nil => refine .exact ?_; simp
    | @bind q b' c' vs qs kind' hole' mode' worded' rest' =>
      refine pair (.exact ?_) (ih rest' left.rest right.rest)
      rw [Pattern.bind.injEq,word_eq names worded worded']
      simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true]
      refine and_comm.trans (and_congr_right fun _ => ?_)
      rw [mode,mode']
      cases c <;> cases c' <;> simp
    | integer kind' value' rest' => exact mismatch whole (.integer kind' value' rest') (by nofun)
    | string kind' worded' rest' => exact mismatch whole (.string kind' worded' rest') (by nofun)
    | bool kind' rest' => exact mismatch whole (.bool kind' rest') (by nofun)
    | sequence kind' get' items' rest' =>
      exact mismatch whole (.sequence kind' get' items' rest') (by nofun)
    | list kind' get' items' rest' => exact mismatch whole (.list kind' get' items' rest') (by nofun)
  | @integer p n i us ps kind value rest ih =>
    intro two left right
    have whole := Arguments.integer (g := g) (word := word) kind value rest
    cases two with
    | nil => refine .exact ?_; simp
    | @integer q m j vs qs kind' value' rest' =>
      refine pair ⟨fun eq => ?_,fun p' eq => ?_⟩ (ih rest' left.rest right.rest)
      · simp only [slot,kind,kind',Prod.mk.injEq,List.cons.injEq,and_true,true_and] at eq
        subst eq
        rw [Heads.Integer.unique value value']
      · cases eq
        obtain ⟨v,mem,own⟩ := left.stored p List.mem_cons_self
        obtain ⟨w,mem',own'⟩ := right.stored q List.mem_cons_self
        have : n = m := plain p' n m i (.inr ⟨v,mem,p,own,kind⟩) (.inr ⟨w,mem',q,own',kind'⟩)
          value value'
        simp only [slot,kind,kind',this]
    | bind kind' hole' mode' worded' rest' =>
      exact mismatch whole (.bind kind' hole' mode' worded' rest') (by nofun)
    | string kind' worded' rest' => exact mismatch whole (.string kind' worded' rest') (by nofun)
    | bool kind' rest' => exact mismatch whole (.bool kind' rest') (by nofun)
    | sequence kind' get' items' rest' =>
      exact mismatch whole (.sequence kind' get' items' rest') (by nofun)
    | list kind' get' items' rest' => exact mismatch whole (.list kind' get' items' rest') (by nofun)
  | @string p n us ps kind worded rest ih =>
    intro two left right
    have whole := Arguments.string (g := g) (word := word) kind worded rest
    cases two with
    | nil => refine .exact ?_; simp
    | @string q m vs qs kind' worded' rest' =>
      refine pair (.exact ?_) (ih rest' left.rest right.rest)
      rw [Pattern.litString.injEq,word_eq names worded worded']
      simp [slot,kind,kind']
    | bind kind' hole' mode' worded' rest' =>
      exact mismatch whole (.bind kind' hole' mode' worded' rest') (by nofun)
    | integer kind' value' rest' => exact mismatch whole (.integer kind' value' rest') (by nofun)
    | bool kind' rest' => exact mismatch whole (.bool kind' rest') (by nofun)
    | sequence kind' get' items' rest' =>
      exact mismatch whole (.sequence kind' get' items' rest') (by nofun)
    | list kind' get' items' rest' => exact mismatch whole (.list kind' get' items' rest') (by nofun)
  | @bool p b us ps kind rest ih =>
    intro two left right
    have whole := Arguments.bool (g := g) (word := word) kind rest
    cases two with
    | nil => refine .exact ?_; simp
    | @bool q b' vs qs kind' rest' =>
      refine pair (.exact ?_) (ih rest' left.rest right.rest)
      rw [Pattern.litBool.injEq]
      cases b <;> cases b' <;> simp [slot,kind,kind']
    | bind kind' hole' mode' worded' rest' =>
      exact mismatch whole (.bind kind' hole' mode' worded' rest') (by nofun)
    | integer kind' value' rest' => exact mismatch whole (.integer kind' value' rest') (by nofun)
    | string kind' worded' rest' => exact mismatch whole (.string kind' worded' rest') (by nofun)
    | sequence kind' get' items' rest' =>
      exact mismatch whole (.sequence kind' get' items' rest') (by nofun)
    | list kind' get' items' rest' => exact mismatch whole (.list kind' get' items' rest') (by nofun)
  | @sequence p j v bs us ps kind get items rest inner ih =>
    intro two left right
    have whole := Arguments.sequence (g := g) (word := word) kind get items rest
    cases two with
    | nil => refine .exact ?_; simp
    | @sequence q j' v' bs' vs qs kind' get' items' rest' =>
      have r := left.groups.first (show Patterns.child p = some j by simp [Patterns.child,kind])
      have r' := right.groups.first (show Patterns.child q = some j' by simp [Patterns.child,kind'])
      refine pair (Mirror.of (inner items' (housed table here r get) (housed table here r' get'))
        ?_ (by rw [Pattern.sequenceValue.injEq])) (ih rest' left.rest right.rest)
      rw [←group_label t faithful r r' get get']
      simp [slot,kind,kind']
    | bind kind' hole' mode' worded' rest' =>
      exact mismatch whole (.bind kind' hole' mode' worded' rest') (by nofun)
    | integer kind' value' rest' => exact mismatch whole (.integer kind' value' rest') (by nofun)
    | string kind' worded' rest' => exact mismatch whole (.string kind' worded' rest') (by nofun)
    | bool kind' rest' => exact mismatch whole (.bool kind' rest') (by nofun)
    | list kind' get' items' rest' => exact mismatch whole (.list kind' get' items' rest') (by nofun)
  | @list p j v bs us ps kind get items rest inner ih =>
    intro two left right
    have whole := Arguments.list (g := g) (word := word) kind get items rest
    cases two with
    | nil => refine .exact ?_; simp
    | @list q j' v' bs' vs qs kind' get' items' rest' =>
      have r := left.groups.first (show Patterns.child p = some j by simp [Patterns.child,kind])
      have r' := right.groups.first (show Patterns.child q = some j' by simp [Patterns.child,kind'])
      refine pair (Mirror.of (inner items' (housed table here r get) (housed table here r' get'))
        ?_ (by rw [Pattern.listValue.injEq])) (ih rest' left.rest right.rest)
      rw [←group_label t faithful r r' get get']
      simp [slot,kind,kind']
    | bind kind' hole' mode' worded' rest' =>
      exact mismatch whole (.bind kind' hole' mode' worded' rest') (by nofun)
    | integer kind' value' rest' => exact mismatch whole (.integer kind' value' rest') (by nofun)
    | string kind' worded' rest' => exact mismatch whole (.string kind' worded' rest') (by nofun)
    | bool kind' rest' => exact mismatch whole (.bool kind' rest') (by nofun)
    | sequence kind' get' items' rest' =>
      exact mismatch whole (.sequence kind' get' items' rest') (by nofun)

/-- The arguments of a clause can be read back from its head. -/
def unhead : Pattern → List Pattern
  | .sequenceValue ps => ps
  | p => [p]

theorem unhead_head (ps : List Pattern) : unhead (RustM3.Clauses.head ps) = ps := by
  rw [RustM3.Clauses.head.eq_def]
  split <;> rfl

theorem head_same {ps qs : List Pattern} :
    RustM3.Clauses.head ps = RustM3.Clauses.head qs ↔ ps = qs := by
  constructor
  · intro same
    rw [←unhead_head ps,same,unhead_head]
  · rintro rfl
    rfl

/-! Property metadata. -/

theorem words_same (names : Words.Identifies g.names) {us vs : List graph.Name}
    (one : ∀ n ∈ us, Worded g word n) (two : ∀ n ∈ vs, Worded g word n) :
    us = vs ↔ us.map word = vs.map word := by
  constructor
  · rintro rfl
    rfl
  · intro same
    have eqs := (map_same word).mp same
    clear same
    induction eqs with
    | nil => rfl
    | cons first _ ih =>
      rw [(word_eq names (one _ List.mem_cons_self) (two _ List.mem_cons_self)).mp first,
        ih (fun n mem => one n (List.mem_cons_of_mem _ mem))
          fun n mem => two n (List.mem_cons_of_mem _ mem)]

/-- A requirement as the canonical model writes it. -/
def shown (word : graph.Name → String) (r : host.Requirement) : KatLang.Ident × Option Nat :=
  (word r.name,r.depth.map (·.val))

theorem depth_same {p q : Option Usize} : p = q ↔ p.map (·.val) = q.map (·.val) := by
  constructor
  · rintro rfl
    rfl
  · intro same
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q => cases same
    | some p =>
      cases q with
      | none => cases same
      | some q => rw [UScalar.eq_of_val_eq (Option.some.inj same)]

theorem owners_same (names : Words.Identifies g.names) {rs ss : List host.Requirement}
    (one : ∀ r ∈ rs, Worded g word r.name) (two : ∀ r ∈ ss, Worded g word r.name) :
    rs = ss ↔ rs.map (shown word) = ss.map (shown word) := by
  constructor
  · rintro rfl
    rfl
  · intro same
    have eqs := (map_same (shown word)).mp same
    clear same
    induction eqs with
    | nil => rfl
    | @cons r s rs ss first _ ih =>
      obtain ⟨title,depth⟩ := Prod.mk.inj first
      have whole : r = s := by
        obtain ⟨n,p⟩ := r
        obtain ⟨m,q⟩ := s
        have eq : n = m :=
          (word_eq names (one _ List.mem_cons_self) (two _ List.mem_cons_self)).mp title
        have eq' : p = q := depth_same.mpr depth
        rw [eq,eq']
      rw [whole,ih (fun r mem => one r (List.mem_cons_of_mem _ mem))
        fun r mem => two r (List.mem_cons_of_mem _ mem)]

theorem owners_form {ns : List graph.Name} {rs : Option (List host.Requirement)} {p : PropDef}
    (one : p.exposure = .localCapturedAncestorParams (ns.map word))
    (two : p.requiredOwnerDepths = rs.map (List.map (shown word))) :
    p.aliasMemberOwnerDepths = (owned ns rs).map (List.map (shown word)) := by
  unfold PropDef.aliasMemberOwnerDepths
  rw [one,two]
  cases rs with
  | none => cases ns <;> rfl
  | some ds => cases ns <;> cases ds <;> rfl

theorem owners_shown {m : graph.Member} {p : graph.Property} {ns : alloc.vec.Vec graph.Name}
    {rs : Option (alloc.vec.Vec host.Requirement)} {a : Algorithm} :
    (property word m p (some (.Captured ns rs)) a).aliasMemberOwnerDepths =
      (owned ns.val (rs.map (·.val))).map (List.map (shown word)) :=
  owners_form rfl (by cases rs <;> rfl)

theorem owned_known {ns : List graph.Name} {rs : Option (alloc.vec.Vec host.Requirement)}
    (known : ∀ v, rs = some v → ∀ r ∈ v.val, Worded g word r.name) {ds : List host.Requirement}
    (eq : owned ns (rs.map (·.val)) = some ds) : ∀ r ∈ ds, Worded g word r.name := by
  cases rs with
  | none => cases eq
  | some v =>
    simp only [owned,Option.map_some] at eq
    split at eq
    · cases eq
    · cases eq
      exact known v rfl

theorem access_alike (names : Words.Identifies g.names) {x y : Option host.Access}
    (one : Known g word x) (two : Known g word y) {m n : graph.Member} {p q : graph.Property}
    {a b : Algorithm} : meaning x = meaning y ↔ exposure word x = exposure word y ∧
      (property word m p x a).aliasMemberOwnerDepths =
        (property word n q y b).aliasMemberOwnerDepths := by
  have quiet {x : Option host.Access} {m : graph.Member} {p : graph.Property} {a : Algorithm}
      (h : ∀ ns rs, x ≠ some (.Captured ns rs)) :
      (property word m p x a).aliasMemberOwnerDepths = none := by
    rcases x with _|_|_|⟨ns,rs⟩
    · rfl
    · rfl
    · rfl
    · exact (h ns rs rfl).elim
  rcases x with _|_|_|⟨ns,rs⟩ <;> rcases y with _|_|_|⟨ms,ss⟩ <;>
    simp [meaning,exposure,quiet]
  rw [owners_shown,owners_shown]
  refine and_congr (words_same names one.1 two.1) ?_
  generalize left : owned ns.val (rs.map (·.val)) = u
  generalize right : owned ms.val (ss.map (·.val)) = v
  cases u with
  | none => cases v <;> simp
  | some u =>
    cases v with
    | none => simp
    | some v =>
      simp only [Option.some.injEq,Option.map_some]
      exact owners_same names (owned_known one.2 left) (owned_known two.2 right)

/-- Two properties that are written alike. -/
def Shares (p q : PropDef) : Prop :=
  p.name = q.name ∧ p.isPublic = q.isPublic ∧
    (p.exposure = q.exposure ∧ p.aliasMemberOwnerDepths = q.aliasMemberOwnerDepths) ∧
      Alike p.alg q.alg

/-- The stored form of a list of canonical declarations. -/
theorem members_each {ms : List graph.Member} {ds : List PropDef}
    (view : View g acc.val word (.members ms) (.members ds)) :
    List.Forall₂ (fun m e => ∃ p a, g.members.val[m.val]? = some p ∧ Worded g word p.name ∧
      Known g word acc.val[m.val]? ∧ View g acc.val word (.body p.body) (.body a) ∧
        e = property word m p acc.val[m.val]? a) ms ds := by
  induction ms generalizing ds with
  | nil => cases view; exact .nil
  | cons m ms ih =>
    cases view with
    | members_cons get worded known body rest =>
      exact .cons ⟨_,_,get,worded,known,body,rfl⟩ (ih rest)

theorem forall_iff {α β : Type} {V : α → β → Prop} {R : α → α → Prop} {S : β → β → Prop}
    {us vs : List α} {es fs : List β} (one : List.Forall₂ V us es) (two : List.Forall₂ V vs fs)
    (each : ∀ x e y f, V x e → V y f → (R x y ↔ S e f)) :
    List.Forall₂ R us vs ↔ List.Forall₂ S es fs := by
  have both : Mirror True (List.Forall₂ R us vs) (List.Forall₂ S es fs) :=
    Mirror.lists one two fun x e y f _ _ _ v w => .exact (each x e y f v w)
  exact ⟨both.sound,both.complete trivial⟩

theorem members_alike (names : Words.Identifies g.names) {ms ns : List graph.Member}
    {ds es : List PropDef} (one : View g acc.val word (.members ms) (.members ds))
    (two : View g acc.val word (.members ns) (.members es)) :
    ms.flatMap (Written.Keys.declaration g acc) = ns.flatMap (Written.Keys.declaration g acc) ↔
      List.Forall₂ Shares ds es := by
  have stored {ms : List graph.Member} {ds : List PropDef}
      (view : View g acc.val word (.members ms) (.members ds)) :
      ∀ m ∈ ms, ∃ p a, g.members.val[m.val]? = some p ∧ g.bodies.val[p.body.val]? = some a := by
    intro m mem
    obtain ⟨e,_,p,a,get,_,_,body,_⟩ := forall_left (members_each view) mem
    obtain ⟨x,get',_⟩ := parts body
    exact ⟨p,x,get,get'⟩
  rw [Written.Keys.members_same (stored one) (stored two)]
  refine forall_iff (members_each one) (members_each two) ?_
  rintro m e n f ⟨p,a,get,worded,known,body,rfl⟩ ⟨q,b,get',worded',known',body',rfl⟩
  have access := access_alike names known known' (m := m) (n := n) (p := p) (q := q) (a := a) (b := b)
  have title := word_eq names worded worded'
  have inner := block_alike body body'
  constructor
  · rintro ⟨p',q',left,right,same⟩
    rw [get] at left
    rw [get'] at right
    cases left
    cases right
    exact ⟨title.mpr same.title,same.public,access.mp same.access,inner.mp same.body⟩
  · rintro ⟨one,two,three,four⟩
    exact ⟨p,q,get,get',title.mp one,two,access.mpr three,inner.mpr four⟩

theorem members_label (t : Tour d [] [root] xs) (faithful : Faithful g acc xs lab)
    (names : Words.Identifies g.names) {i j : graph.Instance} {x y : graph.Algorithm}
    (r : Reached d root (.Body i)) (r' : Reached d root (.Body j))
    (get : g.bodies.val[i.val]? = some x) (get' : g.bodies.val[j.val]? = some y)
    {ds es : List PropDef} (one : View g acc.val word (.members x.properties.val) (.members ds))
    (two : View g acc.val word (.members y.properties.val) (.members es)) :
    lab 3#usize i = lab 3#usize j ↔ List.Forall₂ Shares ds es := by
  rw [faithful 3#usize i j (.inr (.inr (.inr (.inl ⟨rfl,(t.exact _).mpr r⟩))))
    (.inr (.inr (.inr (.inl ⟨rfl,(t.exact _).mpr r'⟩)))),←members_alike names one two]
  simp [description,get,get']

/-! Clauses. -/

/-- Two clauses that are written alike. -/
def SameClause (b c : CondBranch) : Prop := b.pattern = c.pattern ∧ Alike b.body c.body

theorem arms_each {us : List graph.Arm} {bs : List CondBranch}
    (view : View g acc.val word (.arms us) (.arms bs)) :
    List.Forall₂ (fun x b => ∃ v ps a, g.patterns.val[x.patterns.val]? = some v ∧
      Arguments g word v.val ps ∧ View g acc.val word (.body x.body) (.body a) ∧
        b = ⟨RustM3.Clauses.head ps,a⟩) us bs := by
  induction us generalizing bs with
  | nil => cases view; exact .nil
  | cons x us ih =>
    cases view with
    | arms_cons get args body rest => exact .cons ⟨_,_,_,get,args,body,rfl⟩ (ih rest)

theorem heads_reached (table : Table g d) (here : root ∈ d.nodes) {i : graph.Instance}
    {x : graph.Algorithm} (r : Reached d root (.Body i)) (get : g.bodies.val[i.val]? = some x)
    (kind : x.kind = .Family) :
    ∀ u ∈ x.arms.val, Reached d root (.Patterns u.patterns) := by
  intro u mem
  have kids := table.read _ (arrived table here r)
  generalize d.children (.Body i) = arcs at kids
  cases kids with
  | @body _ y members get' owns size =>
    rw [get] at get'
    cases get'
    have head : Reached d root (.Head u.patterns) := by
      refine edge_reached table here r (.body get owns size) (e := bare (.Head u.patterns)) ?_
      simp only [bodyEdges,contents,payload,kind,arms,ite_true,List.mem_append,List.mem_cons,List.mem_flatMap]
      exact .inl (.inr (.inr ⟨u,mem,.inl rfl⟩))
    have kids := table.read _ (arrived table here head)
    generalize d.children (.Head u.patterns) = arcs at kids
    cases kids with
    | head =>
      exact edge_reached table here head .head (e := bare (.Patterns u.patterns)) List.mem_cons_self

theorem arms_label (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    {i j : graph.Instance} {x y : graph.Algorithm}
    (r : Reached d root (.Body i)) (r' : Reached d root (.Body j))
    (get : g.bodies.val[i.val]? = some x) (get' : g.bodies.val[j.val]? = some y)
    (kind : x.kind = .Family) (kind' : y.kind = .Family) {bs cs : List CondBranch}
    (one : View g acc.val word (.arms x.arms.val) (.arms bs))
    (two : View g acc.val word (.arms y.arms.val) (.arms cs)) :
    Mirror P (lab 4#usize i = lab 4#usize j) (List.Forall₂ SameClause bs cs) := by
  have stored {us : List graph.Arm} {bs : List CondBranch}
      (view : View g acc.val word (.arms us) (.arms bs)) :
      ∀ u ∈ us, ∃ a, g.bodies.val[u.body.val]? = some a := by
    intro u mem
    obtain ⟨b,_,v,ps,a,_,_,body,_⟩ := forall_left (arms_each view) mem
    obtain ⟨x,get',_⟩ := parts body
    exact ⟨x,get'⟩
  have same : lab 4#usize i = lab 4#usize j ↔ List.Forall₂ (fun u v =>
      lab 2#usize u.patterns = lab 2#usize v.patterns ∧ parentage g u.body = parentage g v.body)
        x.arms.val y.arms.val := by
    rw [faithful 4#usize i j
        (.inr (.inr (.inr (.inr ⟨rfl,(t.exact _).mpr r,x,get,kind⟩))))
        (.inr (.inr (.inr (.inr ⟨rfl,(t.exact _).mpr r',y,get',kind'⟩)))),
      ←Written.Keys.arms_same (stored one) (stored two)]
    simp [description,get,get']
  refine Mirror.of ?_ same Iff.rfl
  refine Mirror.lists (arms_each one) (arms_each two) ?_
  rintro u b v c mem _ mem' ⟨us,ps,a,pats,args,body,rfl⟩ ⟨vs,qs,a',pats',args',body',rfl⟩
  have left := heads_reached table here r get kind u mem
  have right := heads_reached table here r' get' kind' v mem'
  refine Mirror.of ((arguments_mirror table here t faithful names plain args args'
    (housed table here left pats) (housed table here right pats')).and
      (.exact (block_alike body body'))) ?_ ?_
  · rw [group_label t faithful left right pats pats']
  · exact and_congr_left fun _ => head_same

end RustM4.HostTree
