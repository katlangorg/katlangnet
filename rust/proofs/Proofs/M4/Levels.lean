import Proofs.M4.Index
import Relations.M4.Levels

/-! Direct lookup on well-indexed scopes. The theorem constructs a
complete owner chain for the queried occurrence, including on a miss.
Only the parent rank, the layout invariant of the three tables and the
spelling injection are inputs. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

private theorem fromKey (k : catalog.Key) (a n : Usize) :
    column k a = some n ↔ k.symbols.val = [a,n] ∧ k.coefficients.val = [] := by
  unfold column
  split
  next i x e f =>
    by_cases h : i = a <;> simp [h,e,f]
  next h =>
    simp
    intro eq
    exact fun ec => h _ _ eq ec

theorem member {α : Type} {t : scope.Index α} (h : Aligned t)
    {spell : Spell} (inj : Function.Injective spell) (id n : Usize)
    {out : Option α} (exactly : Exact t id n out) :
    (names t id spell).contains (spell n) = out.isSome := by
  have one : spell n ∈ names t id spell ↔ ∃ x, Entry t id n x := by
    constructor
    · intro mem
      obtain ⟨m,hit,eq⟩ := List.mem_map.mp mem
      obtain rfl := inj eq
      obtain ⟨k,seen,get⟩ := List.mem_filterMap.mp hit
      obtain ⟨s,c⟩ := (fromKey k id m).mp get
      obtain ⟨i,atKey⟩ := List.mem_iff_getElem?.mp seen
      have l := (List.getElem?_eq_some_iff.mp atKey).choose
      rw [h.size] at l
      exact ⟨_,i,k,atKey,s,c,List.getElem?_eq_getElem l⟩
    · rintro ⟨_,_,k,atKey,s,c,_⟩
      exact List.mem_map.mpr ⟨n,List.mem_filterMap.mpr
        ⟨k,List.mem_of_getElem? atKey,(fromKey k id n).mpr ⟨s,c⟩⟩,rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem,one]
  constructor
  · rintro ⟨x,hx⟩
    rw [(exactly x).mpr hx]
    rfl
  · intro yes
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨x,(exactly x).mp hx⟩

variable {s : scope.Scopes} {spell : Spell} {mode : scope.Chain}

theorem stack (mode : scope.Chain) (spell : Spell)
    {height : graph.Instance → Nat} (rank : Ranked s height)
    (i : graph.Instance) (bound : i.val < s.levels.val.length) :
    ∃ levels, Parents s spell mode (some i) levels := by
  generalize eq : height i = h
  induction h using Nat.strongRecOn generalizing i with
  | ind h ih =>
    let a := s.levels.val[i.val]
    have read : s.levels.val[i.val]? = some a := List.getElem?_eq_getElem bound
    have tail : ∃ rest, Parents s spell mode a.parent rest := by
      cases p : a.parent with
      | none => exact ⟨_,.done⟩
      | some j =>
        obtain ⟨b,lt⟩ := rank.link _ _ read _ p
        rw [eq] at lt
        exact ih _ lt _ b rfl
    obtain ⟨rest,t⟩ := tail
    exact ⟨_,.next read t⟩

theorem construct (captures : Aligned s.captures) (inferred : Aligned s.inferred)
    (properties : Aligned s.properties) (inj : Function.Injective spell) (n : graph.Name)
    {id : Option graph.Instance} {levels} (stack : Parents s spell mode id levels) :
    ∃ rs, Chain s n (spell n) mode id rs ∧ rs.map Row.core = levels := by
  induction stack with
  | done => exact ⟨[],.endOf,rfl⟩
  | @next i a rest read _ ih =>
    obtain ⟨rs,chain,eq⟩ := ih
    obtain ⟨p,_,formal⟩ := indexed captures a.signature n
    obtain ⟨q,_,extra⟩ := indexed inferred i n
    obtain ⟨m,_,prop⟩ := indexed properties i n
    let r : Row := ⟨i,a,p,q,m,liftLevel s spell mode i a⟩
    have params : r.core.parameters.contains (spell n) = (parameter mode r).isSome := by
      have hp := member captures inj a.signature n formal
      have hq := member inferred inj i n extra
      have both : (p.or q).isSome = (p.isSome || q.isSome) := by cases p <;> rfl
      cases mode
      · simp only [r,liftLevel,parameter,List.contains_append,hp,hq,both]
      cases atLevel : a.ingress with
      | none => simp only [r,liftLevel,parameter,atLevel,List.contains_append,hp,hq,both]
      | some x => cases x <;> simp only [r,liftLevel,parameter,atLevel,List.contains_append,hp,hq,both]; rfl
    have here : Represents s n (spell n) mode r :=
      ⟨read,formal,extra,prop,params,member properties inj i n prop⟩
    exact ⟨r::rs,.cons here chain,by simp [r,eq]⟩

theorem resolved (captures : Aligned s.captures) (inferred : Aligned s.inferred)
    (properties : Aligned s.properties) (inj : Function.Injective spell)
    {height : graph.Instance → Nat} (rank : Ranked s height) (mode : scope.Chain)
    (i : graph.Instance) (bound : i.val < s.levels.val.length) (n : graph.Name) :
    ∃ levels rs, Parents s spell mode (some i) levels ∧
      Chain s n (spell n) mode (some i) rs ∧ rs.map Row.core = levels ∧
      ∀ answer, scope.Scopes.select s i n mode = .ok answer ↔
        project rs mode 0 (KatLang.selectOwnedDeclaration levels (spell n)) = answer := by
  obtain ⟨levels,parents⟩ := stack mode spell rank i bound
  obtain ⟨rs,chain,eq⟩ := construct captures inferred properties inj n parents
  refine ⟨levels,rs,parents,chain,eq,fun answer => ?_⟩
  rw [←eq]
  exact direct_iff (usable s captures inferred properties) chain answer

end RustM4.Ownership
