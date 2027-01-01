import Proofs.M4.SourceReplayingBegin
import Proofs.M4.Closest
import Proofs.M4.RootedSignatures

/-! The survey reads three different tables. A marker starts at a written
expression in the loaded prefix. A guard may also visit expressions added
later. The closed-list test reads the chosen patterns, but the early use of
a local equation can still require its original patterns. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel Roles SourceScheduledSettlement
open SourceScheduledRewriting (Chained)

variable {a : Analysis} {g h : graph.Graph} {r : References} {s : signature.Selection}
  {n : graph.Node} {spell : Ownership.Spell}

/-- Bounds on the signatures, equation keys and lists read by a role query.
The use table has the length of the detected graph, so no length condition
on that table belongs here. -/
structure Heads (s : signature.Selection) (g : graph.Graph) : Prop where
  signatures : s.system.signatures.val.length = g.bodies.val.length
  equations : ∀ k, signature.Signature.Known (.Equation k) ∈ s.system.signatures.val →
    k.val < s.system.equations.val.length
  external : ∀ p, signature.Signature.Known (.External p) ∈ s.system.signatures.val →
    ∃ xs, Group g p xs
  own : ∀ e ∈ s.system.equations.val, ∃ xs, Group g e.own xs
  answers : ∀ a, some a ∈ s.answers.val → ∃ xs, Group g a.patterns xs

theorem Heads.of_bounds (signatures : s.system.signatures.val.length = g.bodies.val.length)
    (known : ∀ t, signature.Signature.Known t ∈ s.system.signatures.val →
      SourceChoosing.Aimed g s.system.equations.val.length t)
    (own : ∀ e ∈ s.system.equations.val, e.own.val < g.patterns.val.length)
    (answers : ∀ x, some x ∈ s.answers.val → x.patterns.val < g.patterns.val.length)
    (finite : ∀ v ∈ g.patterns.val, ∃ xs, Patterns.Expansion g v.val xs ∧ xs.length < Usize.max) :
    Heads s g := by
  have group : ∀ p : graph.Patterns, p.val < g.patterns.val.length → ∃ xs, Group g p xs := by
    intro p low
    obtain ⟨xs,walk,size⟩ := finite _ (List.getElem_mem low)
    exact ⟨xs,⟨_,List.getElem?_eq_getElem low,walk⟩,size⟩
  exact ⟨signatures,fun k hit => known _ hit,fun p hit => group _ (known _ hit),
    fun e hit => group _ (own e hit),fun x hit => group _ (answers x hit)⟩

/-- Only references in the loaded prefix can name a marker. -/
structure Prefix (a : Analysis) (g : graph.Graph) (r : References) : Prop where
  firm : SourceSettling.Firm a r.scopes r.facts
  stable : Access.Placement.Stable a.program g
  nodes : a.program.nodes.val <+: g.nodes.val
  terms : ∀ e ∈ a.program.nodes.val, Host.Storage.TermAddress a.program a.program.bodies.val.length e.term
  plain : ∀ e ∈ a.program.nodes.val, ∀ x l q, e.term = .Grace x l q →
    ∃ c k, a.program.nodes.val[x.val]? = some c ∧ c.term = .Read k

private theorem Prefix.read (d : Prefix a g r) {i : Nat} {e}
    (read : a.program.nodes.val[i]? = some e) : g.nodes.val[i]? = some e := by
  obtain ⟨_,eq⟩ := d.nodes
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
  exact read

private theorem Prefix.count (d : Prefix a g r) : g.bodies.val.length = a.program.bodies.val.length :=
  d.stable.fixed.length

private theorem Prefix.strip (d : Prefix a g r) (low : n.val < a.program.nodes.val.length) :
    ∃ i e, Plain g n i e ∧ a.program.nodes.val[i.val]? = some e := by
  obtain ⟨e,read⟩ : ∃ e, a.program.nodes.val[n.val]? = some e := ⟨_,List.getElem?_eq_getElem low⟩
  cases link : inner e.term with
  | none => exact ⟨_,_,.here (d.read read) link,read⟩
  | some i =>
    obtain ⟨l,q,term⟩ : ∃ l q, e.term = .Grace i l q := by
      cases h : e.term <;> simp [h,inner] at link
      exact ⟨_,_,by rw [link]⟩
    obtain ⟨c,k,node,bare⟩ := d.plain _ (List.mem_of_getElem? read) i l q term
    exact ⟨_,_,.grace (d.read read) link
      (.here (d.read node) (by rw [bare]; rfl)),node⟩

private theorem Prefix.reference (d : Prefix a g r) (low : n.val < a.program.nodes.val.length) :
    ∃ x, r.facts.references.val[n.val]? = some x :=
  ⟨_,List.getElem?_eq_getElem (by rwa [d.firm.held.references] : n.val < r.facts.references.val.length)⟩

private theorem Prefix.pick (d : Prefix a g r) (low : n.val < a.program.nodes.val.length) :
    ∃ f, Invoked g r.facts n f ∧ ∀ i, f = some i → i.val < a.program.nodes.val.length := by
  obtain ⟨j,e,plain,read⟩ := d.strip low
  have addr := d.terms e (List.mem_of_getElem? read)
  suffices ∃ f, reaches g r.facts j f e.term ∧
      ∀ i, f = some i → i.val < a.program.nodes.val.length by
    obtain ⟨f,link,valid⟩ := this
    exact ⟨f,⟨j,e,plain,link⟩,valid⟩
  have here := (List.getElem?_eq_some_iff.mp read).choose
  generalize e.term = t at addr ⊢
  cases t with
  | Call callee rows =>
    cases addr with
    | ordinary h =>
      obtain ⟨i,x,q,old⟩ := d.strip h.1
      refine ⟨_,⟨i,x,q,rfl⟩,?_⟩
      intro k eq
      split at eq <;> cases eq
      exact (List.getElem?_eq_some_iff.mp old).choose
  | Dot v w z args lex =>
    obtain ⟨x,hit⟩ := d.reference here
    cases addr with
    | ordinary h =>
      obtain ⟨i,y,q,old⟩ := d.strip h.2.2.1
      unfold reaches
      cases route : x.route with
      | Declared m =>
        refine ⟨if args.isSome then some j else none,⟨x,hit,?_⟩,?_⟩
        · rw [route]
        · intro k eq; split at eq <;> cases eq; exact here
      | Extension how =>
        cases how with
        | Always =>
          refine ⟨some i,⟨x,hit,?_⟩,?_⟩
          · rw [route]; exact ⟨i,y,q,rfl⟩
          · intro k eq; cases eq; exact (List.getElem?_eq_some_iff.mp old).choose
        | _ => exact ⟨none,⟨x,hit,by rw [route]⟩,by simp⟩
      | _ => exact ⟨none,⟨x,hit,by rw [route]⟩,by simp⟩
  | _ => exact ⟨none,rfl,by simp⟩

private theorem Prefix.property (d : Prefix a g r) {m : graph.Member}
    (low : m.val < a.program.members.val.length) :
    ∃ p, g.members.val[m.val]? = some p ∧ p.body.val < r.facts.summaries.val.length := by
  rw [d.stable.members,d.firm.held.summaries]
  exact ⟨_,List.getElem?_eq_getElem low,d.firm.ground.members _ (List.getElem_mem low)⟩

private theorem Prefix.space (d : Prefix a g r) (low : n.val < a.program.nodes.val.length) :
    ∃ ns, Space g r.facts n ns ∧ Spaced a.program ns := by
  obtain ⟨x,hit⟩ := d.reference low
  obtain ⟨e,read⟩ : ∃ e, a.program.nodes.val[n.val]? = some e := ⟨_,List.getElem?_eq_getElem low⟩
  have ref := d.firm.held.refers x (List.mem_of_getElem? hit)
  by_cases dot : ∃ i j k l m, e.term = .Dot i j k (some l) m
  · obtain ⟨i,j,k,l,m,eq⟩ := dot
    cases route : x.route with
    | Declared id =>
      have valid := ref.route
      rw [route] at valid
      obtain ⟨p,atP,bound⟩ := d.property valid
      have stored := List.getElem?_eq_getElem bound
      refine ⟨_,⟨e,x,d.read read,hit,?_⟩,
        (d.firm.held.summed _ (List.getElem_mem bound)).surface⟩
      rw [eq,route]
      exact ⟨p,_,atP,stored,rfl⟩
    | _ => exact ⟨.Value,⟨e,x,d.read read,hit,by rw [eq,route]⟩,trivial⟩
  refine ⟨_,⟨e,x,d.read read,hit,?_⟩,ref.receiver⟩
  split
  · exact False.elim (dot ⟨_,_,_,_,_,by assumption⟩)
  · rfl

private theorem Prefix.output (d : Prefix a g r) {ns : «structure».Namespace}
    (valid : Spaced a.program ns) :
    ∃ decl choice, carrier r.scopes ns decl ∧ outputMarker g decl choice := by
  cases ns with
  | Known i =>
    have low : i.val < r.scopes.levels.val.length := d.firm.ground.levels ▸ valid
    obtain ⟨l,atL⟩ : ∃ l, r.scopes.levels.val[i.val]? = some l := ⟨_,List.getElem?_eq_getElem low⟩
    have seat := d.firm.seats l (List.mem_of_getElem? atL)
    unfold SourceScheduledChecks.Seated at seat
    cases ingress : l.ingress with
    | none => exact ⟨none,none,⟨l,atL,by rw [ingress]⟩,rfl⟩
    | some how =>
      cases how with
      | Member m =>
        rw [ingress] at seat
        obtain ⟨p,atP,_⟩ := d.property seat
        exact ⟨some m,_,⟨l,atL,by rw [ingress]⟩,p,atP,rfl⟩
      | _ => exact ⟨none,none,⟨l,atL,by rw [ingress]⟩,rfl⟩
  | _ => exact ⟨none,none,rfl,rfl⟩

theorem Prefix.marker (d : Prefix a g r) (valid : Present g r n) :
    ∃ choice, Mark g r n choice := by
  unfold Mark
  cases raw : written r.map n with
  | none => exact ⟨none,rfl⟩
  | some i =>
    have bound := valid.raw i raw
    rw [d.firm.held.references] at bound
    obtain ⟨x,hit⟩ := d.reference bound
    obtain ⟨e,read⟩ : ∃ e, g.nodes.val[n.val]? = some e := ⟨_,List.getElem?_eq_getElem valid.node⟩
    have target : ∃ f, (if bare e.term && x.lowered.isNone && (member g r n).isSome then
        ∃ m y, Plain g i m y ∧ f = some m else Invoked g r.facts i f) ∧
        ∀ j, f = some j → j.val < a.program.nodes.val.length := by
      split
      · obtain ⟨m,y,q,atM⟩ := d.strip bound
        refine ⟨some m,⟨m,y,q,rfl⟩,?_⟩
        intro j eq
        cases eq
        exact (List.getElem?_eq_some_iff.mp atM).choose
      · exact d.pick bound
    obtain ⟨f,pick,old⟩ := target
    cases f with
    | none => exact ⟨none,e,x,none,read,hit,pick,rfl⟩
    | some j =>
      obtain ⟨ns,place,ok⟩ := d.space (old j rfl)
      obtain ⟨decl,choice,via,output⟩ := d.output ok
      exact ⟨choice,e,x,some j,read,hit,pick,ns,decl,place,via,output⟩

/-- The extra bounds used to descend from a pending dot to its receiver. -/
structure Receivers (a : Analysis) (g : graph.Graph) (r : References) : Prop where
  length : r.map.places.val.length = g.nodes.val.length
  origins : ∀ p ∈ r.map.places.val, ∀ i, p.origin = .Written i → i.val < a.program.nodes.val.length
  chained : Chained g.nodes.val

private theorem Prefix.refers (d : Prefix a g r) {x} (obs : observation r n = some x) :
    Refers a.program x := by
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp obs
  exact d.firm.held.refers x (List.mem_of_getElem? read)

private theorem Prefix.endpoint (d : Prefix a g r) {i m} (call : invoked g r m = some i) :
    i.val < g.bodies.val.length := by
  simp only [invoked,Option.bind_eq_bind,Option.bind_eq_some_iff,d.stable.members] at call
  obtain ⟨p,hit,x,stored,eq⟩ := call
  have bound := (d.firm.held.summed x (List.mem_of_getElem? stored)).endpoint
  have body := d.firm.ground.members p (List.mem_of_getElem? hit)
  rw [d.count]
  cases h : x.endpoint <;> rw [h] at eq bound <;> cases eq <;> assumption

private theorem resolution_bound {x m} (ok : Selected g x) (found : selected x = some m) :
    m.val < g.members.val.length := by
  cases x <;> cases found <;> exact ok

private theorem declared_bound {x m t} (ok : Refers g x) (found : declared t x = some m) :
    m.val < g.members.val.length := by
  cases t with
  | Read => exact resolution_bound ok.resolution found
  | Dot =>
    have valid := ok.route
    cases h : x.route <;> rw [h] at valid <;> simp [declared,h] at found
    subst m
    exact valid
  | _ => cases found

theorem Prefix.present (d : Prefix a g r) (more : Receivers a g r)
    (empty : r.facts.recovered.entries.val = []) (low : n.val < g.nodes.val.length) :
    Present g r n := by
  refine ⟨empty,low,by rwa [more.length],?_,?_,?_,?_,?_⟩
  · intro i raw
    obtain ⟨p,atP,src⟩ := Option.bind_eq_some_iff.mp raw
    rw [d.firm.held.references]
    apply more.origins _ (List.mem_of_getElem? atP)
    cases h : p.origin <;> simp [h] at src
    rw [src]
  · intro m found
    simp only [member,Option.bind_eq_bind,Option.bind_eq_some_iff] at found
    obtain ⟨_,_,_,obs,hit⟩ := found
    exact d.property (declared_bound (d.refers obs) hit)
  · intro i call
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp call
    split at eq
    · cases eq
    exact d.endpoint eq
  · intro x m obs hit
    exact d.property (resolution_bound (d.refers obs).resolution hit)
  · intro i call
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp call
    exact d.endpoint eq

private theorem Heads.catalog (bounds : Heads s g) (d : Prefix a g r) {x}
    (obs : observation r n = some x) : Catalog s.system x.receiver := by
  constructor
  · intro i eq
    have low := (d.refers obs).receiver
    rw [eq] at low
    rw [bounds.signatures,d.count]
    exact low
  · intro i sig k _ hit link
    cases sig with
    | Known target =>
      cases target <;> cases link
      exact bounds.equations _ (List.mem_of_getElem? hit)
    | _ => cases link

theorem Prefix.guard (d : Prefix a g r) (more : Receivers a g r) (bounds : Heads s g)
    (valid : Present g r n) : ∃ k, Guarded s.system g r n k := by
  obtain ⟨rank,down⟩ := more.chained
  have below : ∀ (i : graph.Node) e x m, g.nodes.val[i.val]? = some e →
      observation r i = some x → continueAt e.term x.route = some m →
      m.val < g.nodes.val.length ∧ rank m.val < rank i.val := by
    intro i e x m read _ link
    unfold continueAt at link
    split at link
    · rename_i v w z f eq
      split at link <;> cases link
      exact down _ _ _ w z f read eq
    cases link
  obtain ⟨k,path,_⟩ := decide_guard (fun i => rank i.val)
    (fun _ => d.present more valid.uniqueNames) (fun _ _ => bounds.catalog d) below valid.node
  exact ⟨k,path⟩

private def Stored (g : graph.Graph) (ps : Option graph.Patterns) : Prop :=
  ∀ p, ps = some p → ∃ xs, Group g p xs

private theorem Heads.saved (bounds : Heads s g) (k : signature.Key) :
    Stored g (Roles.saved s.answers.val k) := by
  intro p eq
  cases atK : s.answers.val[k.val]? with
  | none => simp [Roles.saved,atK] at eq
  | some x =>
    cases x with
    | none => simp [Roles.saved,atK] at eq
    | some ans =>
      simp [Roles.saved,atK] at eq
      subst p
      exact bounds.answers ans (List.mem_of_getElem? atK)

private theorem Heads.lookup (bounds : Heads s g) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) :
    ∃ ps early, Head s.system s.answers.val i ps early ∧ Stored g ps ∧ Stored g early := by
  rw [← bounds.signatures] at low
  obtain ⟨sig,hit⟩ : ∃ sig, s.system.signatures.val[i.val]? = some sig :=
    ⟨_,List.getElem?_eq_getElem low⟩
  have empty : Stored g none := by simp [Stored]
  cases sig with
  | Absent => exact ⟨_,_,.absent hit,empty,empty⟩
  | Family => exact ⟨_,_,.family hit,empty,empty⟩
  | Known target =>
    have mem := List.mem_of_getElem? hit
    cases target with
    | External ps =>
      have valid : Stored g (some ps) := by intro p eq; cases eq; exact bounds.external _ mem
      exact ⟨_,_,.external hit,valid,valid⟩
    | Equation k =>
      have atK := List.getElem?_eq_getElem (bounds.equations k mem)
      refine ⟨_,_,.localHead hit atK,bounds.saved k,?_⟩
      split
      · intro p eq
        cases eq
        exact bounds.own _ (List.mem_of_getElem? atK)
      · exact bounds.saved k

private theorem Stored.needs {ps : Option graph.Patterns} (stored : Stored g ps) :
    ∃ b, Requirement g ps b := by
  cases ps with
  | none => exact ⟨_,rfl⟩
  | some p =>
    obtain ⟨_,⟨v,read,_⟩,_⟩ := stored p rfl
    exact ⟨_,v,read,rfl⟩

private theorem lexical {env : scope.Scopes} {k i} (up : Climb env k i) (spell : Ownership.Spell) :
    ∃ ls, Ownership.Parents env spell .Lexical i ls := by
  induction up with
  | top => exact ⟨_,.done⟩
  | up read _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.next read tail⟩

private def Costs (g : graph.Graph) (r : References) (spell : Ownership.Spell)
    (supplied : Usize × Usize → Bool) (cost : Usize × Usize → Nat) : Prop :=
  ∀ (i : graph.Instance) (p : graph.Patterns),
    i.val < g.bodies.val.length → (∃ xs, Group g p xs) →
    ∃ levels xs, Ownership.Parents r.scopes spell .Lexical (some i) levels ∧
      Group g p xs ∧ supplied (i,p) = (lacking spell levels xs).isEmpty ∧
      cost (i,p) = inspections spell levels xs

private theorem Prefix.costs (d : Prefix a g r) (spell : Ownership.Spell) :
    ∃ supplied cost, Costs g r spell supplied cost := by
  have choices : ∀ (i : graph.Instance) (p : graph.Patterns),
      i.val < g.bodies.val.length → (∃ xs, Group g p xs) →
      ∃ levels xs, Ownership.Parents r.scopes spell .Lexical (some i) levels ∧ Group g p xs := by
    intro i p owner low
    rw [d.count] at owner
    obtain ⟨ls,parents⟩ := lexical (d.firm.ground.climb i owner) spell
    obtain ⟨xs,walk⟩ := low
    exact ⟨ls,xs,parents,walk⟩
  choose! ls ps valid using choices
  exact ⟨fun (i,p) => (lacking spell (ls i p) (ps i p)).isEmpty,
    fun (i,p) => inspections spell (ls i p) (ps i p),fun i p left right =>
      ⟨_,_,(valid i p left right).1,(valid i p left right).2,rfl,rfl⟩⟩

private theorem Prefix.head (d : Prefix a g r) (bounds : Heads s g) {supplied cost}
    (bills : Costs g r spell supplied cost) (valid : Present g r n) :
    ∃ gate required, ∀ m : Inputs, m.gate n = gate → m.required n = required →
      m.supplied = supplied → m.cost = cost → Query s g r spell m n := by
  unfold Query
  cases orig : original r n with
  | none => exact ⟨none,false,fun _ x y _ _ => ⟨x,y⟩⟩
  | some site =>
    have owner : site.owner.val < g.bodies.val.length := by
      obtain ⟨i,_,atI⟩ := Option.bind_eq_some_iff.mp orig
      apply (d.count ▸ d.firm.owners site : some site ∈ r.scopes.sites.val → _)
      cases read : r.scopes.sites.val[i.val]? with
      | none => simp [read] at atI
      | some o =>
        change r.scopes.sites.val[i.val]?.join = some site at atI
        rw [read] at atI
        change o = some site at atI
        exact List.mem_of_getElem? (read.trans (congrArg some atI))
    have body := List.getElem?_eq_getElem owner
    cases call : callee g r n with
    | none => exact ⟨none,false,fun _ x y _ _ => ⟨_,body,x,y⟩⟩
    | some id =>
      obtain ⟨ps,early,head,stored,first⟩ := bounds.lookup (valid.body id call)
      obtain ⟨required,req⟩ := first.needs
      obtain ⟨needed,need⟩ := stored.needs
      by_cases ask : (closed g.bodies.val[site.owner.val].kind && needed) = true
      · cases ps with
        | none =>
          have : needed = false := need
          simp [this] at ask
        | some p =>
          obtain ⟨ls,xs,par,walk,ok,bill⟩ := bills _ p owner (stored p rfl)
          refine ⟨some (site.owner,p),required,fun m x y u v =>
            ⟨_,body,_,_,_,head,y.symm ▸ req,need,?_⟩⟩
          rw [ite_eq_left ask]
          exact ⟨p,rfl,x,ls,xs,par,walk,by rw [u]; exact ok,by rw [v]; exact bill⟩
      · refine ⟨none,required,fun m x y _ _ => ⟨_,body,_,_,_,head,y.symm ▸ req,need,?_⟩⟩
        rw [ite_eq_right ask]
        exact x

/-- All occurrences share a single inputs table. In particular a pair
of owner and chosen pattern list is charged identically at every gate. -/
theorem queries (d : Prefix a g r) (more : Receivers a g r) (bounds : Heads s g)
    (spell : Ownership.Spell) : ∃ m, Roles.Queries s g r spell m := by
  obtain ⟨supplied,cost,bills⟩ := d.costs spell
  choose! marker mark using fun n (v : Present g r n) => d.marker v
  choose! guard path using fun n (v : Present g r n) => d.guard more bounds v
  choose! gate required ask using fun n (v : Present g r n) => d.head bounds bills v
  exact ⟨⟨marker,gate,supplied,cost,required,guard⟩,fun v => mark _ v,
    fun v => ask _ v _ rfl rfl rfl rfl,fun v => path _ v⟩

end RustM4.Configured.SourceFinalSurvey
