import Proofs.M4.SourceScheduledResolutionFits
import Proofs.M4.SourceSettlingRegion
import Proofs.M4.SourceSharedFallbacksTable

/-! In a program each dot that the scope builder can record has a fallback
name of its own. Two dots above one name have receivers of one origin. If
that is the name of another dot, then the receivers are one dot already,
because the name is older. Otherwise they are one expression. An expression
has one holder, so the two dots are the same.

The scope builder leaves neither the part of the program where this holds
nor the stored names beside it, and it records an expression once. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel Ownership
open SourceImage.Discovery (Job)
open SourceScheduledResolution (Leads Shared callee)
open SourceSettling (Sole Rooted)

/-- The cell of an expression in a program. -/
def ofTerm : graph.Term → Cell
  | .Dot r _ _ _ f => .dot r.val f.val
  | .Grace n _ _ => .grace n.val
  | _ => .other

/-- The expressions of a program as cells. -/
def terms (g : graph.Graph) : List Cell := g.nodes.val.map fun e => ofTerm e.term

variable {g : graph.Graph} {p : prelude.Prelude} {s t u : scope.Scopes} {i : graph.Instance}
  {a : graph.Algorithm} {n m x : graph.Node} {bodies : graph.Instance → Prop}
  {nodes side : graph.Node → Prop} {up : graph.Node → Option Job}
  {write : graph.Instance → Option graph.Member} {K : Nat → Bool × Nat}

private theorem term_at {e} (read : g.nodes.val[n.val]? = some e) :
    (terms g)[n.val]? = some (ofTerm e.term) := by
  simp [terms,read]

/-! ## One dot for a name -/

/-- A live dot holds its receiver and a live mark its operand. -/
private theorem held (part : Sole g bodies nodes side up write) (live : nodes n) {i : Nat}
    (here : (∃ f, (terms g)[n.val]? = some (.dot i f)) ∨ (terms g)[n.val]? = some (.grace i)) :
    ∃ m : graph.Node, m.val = i ∧ nodes m ∧ up m = some (.row n) := by
  obtain ⟨e,xs,read,order,_,parts,_⟩ := part.node n live
  rw [term_at read] at here
  cases term : e.term <;> rw [term] at here order <;> simp [ofTerm] at here
  case Grace m _ _ =>
    cases Option.some.inj order
    exact ⟨m,here,(parts _ List.mem_cons_self).2 (by simp [tagged])⟩
  case Dot m _ _ o _ =>
    have hit : tagged .Receiver m ∈ xs := by
      cases o with
      | none =>
        cases Option.some.inj order
        exact List.mem_cons_self
      | some =>
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp order
        exact List.mem_cons_self
    exact ⟨m,here,(parts _ hit).2 (by simp [tagged])⟩

/-- Below a receiver that is no dot there is one expression, held by it or by its dot. -/
private theorem settled (part : Sole g bodies nodes side up write) (live : nodes m)
    (other : ¬∃ r f, (terms g)[m.val]? = some (.dot r f)) :
    ∃ x : graph.Node, x.val = bare (terms g) m.val ∧
      (x = m ∨ up x = some (.row m) ∧ ∃ i, (terms g)[m.val]? = some (.grace i)) ∧
      origin (terms g) m.val = (false,bare (terms g) m.val) := by
  have plain : origin (terms g) m.val = (false,bare (terms g) m.val) := by
    unfold origin
    split
    · next r f read => exact (other ⟨r,f,read⟩).elim
    rfl
  by_cases mark : ∃ i, (terms g)[m.val]? = some (.grace i)
  · obtain ⟨i,read⟩ := mark
    obtain ⟨x,rfl,_,above⟩ := held part live (.inr read)
    exact ⟨x,by simp [bare,read],.inr ⟨above,_,read⟩,plain⟩
  refine ⟨m,?_,.inl rfl,plain⟩
  unfold bare
  split
  · next i read => exact (mark ⟨i,read⟩).elim
  rfl

private theorem single (part : Sole g bodies nodes side up write) (fine : Fine K (terms g)) :
    ∀ (k : Nat) (a b : graph.Node) r f r' f', nodes a → nodes b →
      (terms g)[a.val]? = some (.dot r f) → (terms g)[b.val]? = some (.dot r' f') →
      bare (terms g) f = k → bare (terms g) f' = k → a = b := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro a b r f r' f' liveA liveB readA readB nameA nameB
  obtain ⟨m,rfl,liveM,aboveM⟩ := held part liveA (.inl ⟨f,readA⟩)
  obtain ⟨n,rfl,liveN,aboveN⟩ := held part liveB (.inl ⟨f',readB⟩)
  have chosen : origin (terms g) m.val = K k := by
    have dot : Sound K (terms g) (.dot m.val f) := fine.each _ (List.mem_of_getElem? readA)
    rw [dot.2.2,nameA]
  have same : origin (terms g) n.val = K k := by
    have dot : Sound K (terms g) (.dot n.val f') := fine.each _ (List.mem_of_getElem? readB)
    rw [dot.2.2,nameB]
  suffices one : m = n by
    subst one
    cases aboveM.symm.trans aboveN
    rfl
  by_cases dotM : ∃ r f, (terms g)[m.val]? = some (.dot r f)
  · obtain ⟨_,y,readM⟩ := dotM
    have left : origin (terms g) m.val = (true,bare (terms g) y) := by simp [origin,readM]
    by_cases dotN : ∃ r f, (terms g)[n.val]? = some (.dot r f)
    · obtain ⟨_,z,readN⟩ := dotN
      have right : origin (terms g) n.val = (true,bare (terms g) z) := by simp [origin,readN]
      have eq := (Prod.mk.inj (left.symm.trans (chosen.trans (same.symm.trans right)))).2
      exact ih _ (fine.down k _ (chosen.symm.trans left)) m n _ _ _ _ liveM liveN readM readN rfl
        eq.symm
    obtain ⟨_,_,_,right⟩ := settled part liveN dotN
    cases left.symm.trans (chosen.trans (same.symm.trans right))
  obtain ⟨x,atX,kindX,left⟩ := settled part liveM dotM
  by_cases dotN : ∃ r f, (terms g)[n.val]? = some (.dot r f)
  · obtain ⟨_,z,readN⟩ := dotN
    have right : origin (terms g) n.val = (true,bare (terms g) z) := by simp [origin,readN]
    cases left.symm.trans (chosen.trans (same.symm.trans right))
  obtain ⟨y,atY,kindY,right⟩ := settled part liveN dotN
  have eq := (Prod.mk.inj (left.symm.trans (chosen.trans (same.symm.trans right)))).2
  obtain rfl : x = y := UScalar.eq_of_val_eq (atX.trans (eq.trans atY.symm))
  rcases kindX with rfl | ⟨markM,_,readM⟩ <;> rcases kindY with rfl | ⟨markN,_,readN⟩
  · rfl
  · cases aboveM.symm.trans markN
    cases readA.symm.trans readN
  · cases aboveN.symm.trans markM
    cases readB.symm.trans readM
  cases markM.symm.trans markN
  rfl

/-! ## Names of recorded dots -/

/-- `plain` passes the one mark that can stand above a name. -/
private theorem plain_bare (fine : Fine K (terms g)) (run : «structure».plain g n = .ok x) :
    x.val = bare (terms g) n.val := by
  rw [«structure».plain,«structure».plain_loop] at run
  obtain ⟨e,read,run⟩ := returned run
  have cell := term_at ((Admit.expr_iff ..).mp read)
  cases term : e.term <;> rw [term] at run cell
  case Grace k _ _ =>
    have inner : (terms g)[k.val]? = some .other := fine.each _ (List.mem_of_getElem? cell)
    dsimp only at run
    rw [«structure».plain_loop] at run
    obtain ⟨e',read',run⟩ := returned run
    have again := (term_at ((Admit.expr_iff ..).mp read')).symm.trans inner
    cases term' : e'.term <;> rw [term'] at run again <;>
      first
      | (cases Result.ok_injective run
         simp [bare,cell,ofTerm])
      | simp [ofTerm] at again
  all_goals
    cases Result.ok_injective run
    simp [bare,cell,ofTerm]

private theorem called (part : Sole g bodies nodes side up write) (fine : Fine K (terms g))
    (live : nodes n ∨ side n) (hit : callee g n = some x) :
    nodes n ∧ ∃ r f, (terms g)[n.val]? = some (.dot r f) ∧ bare (terms g) f = x.val := by
  unfold callee at hit
  split at hit
  case isFalse => cases hit
  next known =>
  obtain ⟨e,m,_,_,_,c,read,term,run⟩ : Leads g n x := Option.some.inj hit ▸ known.choose_spec
  refine ⟨live.resolve_right fun aside => ?_,m.val,c.val,by rw [term_at read,term]; rfl,
    (plain_bare fine run).symm⟩
  obtain ⟨e',again,shape⟩ := part.side n aside
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨_,other⟩ | ⟨_,_,_,other,_⟩ <;> cases term.symm.trans other

private theorem few (part : Sole g bodies nodes side up write) (fine : Fine K (terms g))
    {ns : List graph.Node} (once : ns.Nodup) (live : ∀ n ∈ ns, nodes n ∨ side n) :
    (ns.filterMap (callee g)).count x ≤ 1 := by
  refine List.nodup_iff_count_le_one.mp (List.pairwise_filterMap.mpr ?_) x
  refine once.imp_of_mem fun {a b} memA memB apart y hitY z hitZ same => apart ?_
  subst same
  obtain ⟨liveA,_,_,readA,nameA⟩ := called part fine (live a memA) hitY
  obtain ⟨liveB,_,_,readB,nameB⟩ := called part fine (live b memB) hitZ
  exact single part fine _ a b _ _ _ _ liveA liveB readA readB nameA nameB

/-! ## The scope builder -/

private theorem rooted (part : Sole g bodies nodes side up write) (here : bodies i)
    (read : g.bodies.val[i.val]? = some a) : Rooted g bodies nodes up write i a := by
  obtain ⟨_,again,stead⟩ := part.body i here
  exact Option.some.inj (read.symm.trans again) ▸ stead

private theorem outputs (part : Sole g bodies nodes side up write) (here : bodies i)
    (read : g.bodies.val[i.val]? = some a) {ns} (rows : containsRows g a.output ns) :
    ∀ n ∈ ns, nodes n := by
  obtain ⟨v,stored,rfl⟩ := rows
  obtain ⟨_,again,_,inside⟩ := (rooted part here read).output
  cases Option.some.inj (stored.symm.trans again)
  exact fun n hit => (inside n hit).1

private theorem numbered {o : graph.Instance} {k xs rs} (rows : Consecutive o k xs rs) :
    ∀ r ∈ rs, r.value ∈ xs := by
  induction rows with
  | endAt => simp
  | next _ ih => simpa using fun r hit => .inr (ih r hit)

private theorem woven (part : Sole g bodies nodes side up write) {o ns ms k m rs}
    (own : ∀ n ∈ ns, nodes n) (rows : Woven g o ns ms k m rs) :
    (∀ m ∈ ms, ∃ x, g.members.val[m.val]? = some x ∧ bodies x.body) → ∀ r ∈ rs, nodes r.value := by
  induction rows with
  | nil => simp
  | skip _ _ _ _ ih => exact fun all => ih fun m hit => all m (List.mem_cons_of_mem _ hit)
  | holder get body _ stored tail _ ih =>
    intro all r hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact own _ (List.mem_of_mem_drop (List.mem_of_mem_take (numbered tail r hit)))
      obtain ⟨n,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨_,again,inside⟩ := all _ List.mem_cons_self
      cases Option.some.inj (get.symm.trans again)
      exact outputs part inside body stored n mem
    exact ih (fun m hit => all m (List.mem_cons_of_mem _ hit)) r hit

/-- A written row is an output of the body or of one of its right sides. -/
private theorem written (part : Sole g bodies nodes side up write) (here : bodies i) {rs}
    (rows : Written g i rs) : ∀ r ∈ rs, nodes r.value := by
  obtain ⟨a,ns,k,left,right,read,output,mixed,tail,rfl⟩ := rows
  have own := outputs part here read output
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven part own mixed (fun m mem =>
      ((rooted part here read).members m mem).imp fun _ h => ⟨h.1,h.2.1⟩) r hit
  exact own _ (List.mem_of_mem_drop (numbered tail r hit))

/-- The operands of a live expression are live or stored names, and so is its block. -/
private theorem operands (part : Sole g bodies nodes side up write) (here : nodes n ∨ side n) {e}
    (read : g.nodes.val[n.val]? = some e) :
    (∀ xs, children g e.term = some xs → ∀ x ∈ xs, nodes x.1 ∨ side x.1) ∧
      ∀ i, e.term = .Block i → bodies i := by
  rcases here with here | here
  · obtain ⟨_,_,again,order,_,parts,blocks⟩ := part.node n here
    cases Option.some.inj (read.symm.trans again)
    refine ⟨fun xs same x hit => ?_,blocks⟩
    cases Option.some.inj (order.symm.trans same)
    by_cases beside : x.2 = .inr .Fallback
    · exact .inr ((parts x hit).1 beside)
    exact .inl ((parts x hit).2 beside).1
  obtain ⟨_,again,shape⟩ := part.side n here
  cases Option.some.inj (read.symm.trans again)
  rcases shape with ⟨_,eq⟩ | ⟨_,_,_,eq,inner⟩ <;> rw [eq]
  · exact ⟨fun _ order => by cases Option.some.inj order; simp,nofun⟩
  refine ⟨fun _ order => ?_,nofun⟩
  cases Option.some.inj order
  simpa [tagged] using .inr inner

private def Due (bodies : graph.Instance → Prop) (nodes side : graph.Node → Prop) :
    scope.Task → Prop
  | .Enter e => bodies e.body
  | .Visit n _ | .Children n _ _ => nodes n ∨ side n

private def Inside (nodes side : graph.Node → Prop) (s : scope.Scopes) : Prop :=
  ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, nodes n ∨ side n

/-- The tasks of a new level. -/
private theorem queued (part : Sole g bodies nodes side up write) {e : scope.Entry}
    (here : bodies e.body) (read : g.bodies.val[e.body.val]? = some a) {rows work}
    (rest : Written g e.body rows) (new : adopted g e rows a work) :
    ∀ y ∈ work, Due bodies nodes side y := by
  have stead := rooted part here read
  intro y hit
  unfold adopted at new
  split at new
  · next family =>
    obtain ⟨len,each⟩ := new
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hit
    have low := len ▸ (List.getElem?_eq_some_iff.mp at_).choose
    have cap := low.trans_le a.arms.property
    obtain ⟨k,rfl⟩ : ∃ k : Usize, k.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    cases Option.some.inj (at_.symm.trans (each k _ (List.getElem?_eq_getElem low)))
    exact stead.arms family _ (List.getElem_mem low)
  obtain ⟨_,⟨_,stored,rfl⟩,rfl⟩ := new
  rcases List.mem_append.mp hit with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
      obtain ⟨_,again,inside⟩ := stead.opens
      cases Option.some.inj (stored.symm.trans again)
      exact .inl (inside n mem)
    obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨_,get,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    obtain ⟨_,again,inside,_⟩ := stead.members m mem
    cases Option.some.inj (get.symm.trans again)
    exact inside
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
  exact .inl (written part here rest r mem)

private theorem advance (part : Sole g bodies nodes side up write) {y ts us}
    (old : Inside nodes side s) (due : ∀ z ∈ y :: ts, Due bodies nodes side z)
    (event : Event g p s ts y u us) :
    Inside nodes side u ∧ ∀ z ∈ us, Due bodies nodes side z := by
  have first := due y List.mem_cons_self
  have rest : ∀ z ∈ ts, Due bodies nodes side z := fun z hit => due z (List.mem_cons_of_mem _ hit)
  cases event with
  | shared => exact ⟨old,rest⟩
  | present => exact ⟨old,rest⟩
  | last => exact ⟨old,rest⟩
  | openLevel slot _ registered =>
    obtain ⟨_,_,_,_,_,levels,rows,work⟩ := registered.placed
    refine ⟨fun l mem n hit => ?_,fun z hit => (List.mem_append.mp hit).elim
      (queued part first slot.body rows work z) (rest z)⟩
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old l mem n hit
      exact old _ (List.mem_of_getElem? slot.level) n hit
    exact old _ (List.mem_of_getElem? slot.ancestor) n hit
  | occurrence read _ here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    refine ⟨fun l mem m hit => ?_,fun z hit => (List.mem_cons.mp hit).elim ?_ (rest z)⟩
    · rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old l mem m hit
      change m ∈ v.val at hit
      rw [added] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old _ (List.mem_of_getElem? here) m hit
      cases List.mem_singleton.mp hit
      exact first
    rintro rfl
    unfold continues at bound
    split at bound
    · next b form =>
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
      have inside := (operands part first read).2 b form
      unfold below
      split <;> exact inside
    cases Option.some.inj bound
    exact first
  | @child n e xs x pos r j k read order index _ =>
    refine ⟨old,fun z hit => (List.mem_cons.mp hit).elim ?_ fun hit =>
      (List.mem_cons.mp hit).elim (fun eq => eq ▸ first) (rest z)⟩
    rintro rfl
    have inside := (operands part first read).1 xs order _ (List.mem_of_getElem? index)
    cases pos <;> exact inside

/-- The scope builder records only expressions of the part and the names beside them. -/
private theorem recorded (part : Sole g bodies nodes side up write)
    {entry : Option graph.Instance} (here : ∀ i, entry = some i → bodies i)
    (source : Completion.ScopeOrigins g p entry s) : Inside nodes side s := by
  obtain ⟨base,math,first,last,_,start,_,_,_,history,_,_,_,_,_,_,_,flags⟩ := source
  have before : Inside nodes side first := by
    obtain ⟨l,_,_,_,_,_,none,_,levels⟩ := start.levels
    intro k mem n hit
    have blank : k.occurrences.val = [] := by
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · rw [List.eq_of_mem_replicate mem]
          exact none
        exact none
      exact none
    rw [blank] at hit
    cases hit
  have done : Inside nodes side last := by
    cases entry with
    | none =>
      change last = first at history
      exact history ▸ before
    | some i =>
      obtain ⟨a,_,path⟩ := history
      have walk : ∀ {t us}, Prefix g p first (firstTask p i a) t us →
          Inside nodes side t ∧ ∀ z ∈ us, Due bodies nodes side z := fun path => by
        induction path with
        | refl => exact ⟨before,fun z hit => by cases List.mem_singleton.mp hit; exact here i rfl⟩
        | next _ event ih => exact advance part ih.1 ih.2 event
      exact (walk path).1
  intro l mem n hit
  obtain ⟨j,at_⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨low,rfl⟩ := at_
  have pair := flags.get (flags.length_eq ▸ low) low
  simp only [List.get_eq_getElem] at pair
  rw [pair] at hit
  exact done _ (List.getElem_mem _) n hit

/-- Every dot of a level leads to a name of its own. -/
theorem shared (part : Sole g bodies nodes side up write) (fine : Fine K (terms g))
    {entry : Option graph.Instance} (here : ∀ i, entry = some i → bodies i)
    (source : Completion.ScopeOrigins g p entry s) : Shared g s := fun _ _ l read _ =>
  have mem := List.mem_of_getElem? read
  (few part fine ((SourceReachedSettlement.Marks.recorded source).once l mem)
    (recorded part here source l mem)).trans (by decide)

end RustM4.Configured.SourceSharedFallbacks
