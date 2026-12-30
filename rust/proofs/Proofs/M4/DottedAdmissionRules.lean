import Proofs.M4.DottedAdmissionGraph

/-! No lexical path can turn a dotted target into a cycle. Every dot
ends in member M, which has no declaration. The bare Z can only denote
the first ordinary body. This holds even for contexts that never occur. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

variable {z : Size} {block : Bool} {s : host.Submission} {g : graph.Graph}
  {keep : graph.Instance → Bool} {path : Path} {i : graph.Instance} {n : graph.Name}

private theorem property (h : familyChart z block s) {j}
    (hit : declared s.arena i n = some j) : 0 < n.val ∧ (n.val = 1 → j.val = 0) := by
  unfold declared at hit
  cases b : body s.arena i with
  | none => simp [b] at hit
  | some a =>
    simp only [b,Option.bind_some] at hit
    split at hit
    · cases hit
    obtain ⟨p,mem,selected⟩ := List.exists_of_findSome?_eq_some hit
    split at selected <;> try contradiction
    cases Option.some.inj selected
    rename_i same
    subst n
    obtain ⟨_,_,get⟩ := List.mem_filterMap.mp mem
    have d := h.table p (List.mem_of_getElem? get)
    exact ⟨d.1,d.2.2.1⟩

private theorem endZ (h : familyChart z block s) (key : n.val = 1)
    {x} (hit : lexical s.arena n path = some x) : target s.arena x.id = none := by
  have zero : x.id.val = 0 := by
    induction path with
    | nil => cases hit
    | cons j p ih =>
      rw [lexical] at hit
      cases eq : declared s.arena j n with
      | none => rw [eq] at hit; exact ih hit
      | some a =>
        rw [eq] at hit
        cases Option.some.inj hit
        exact (property h eq).2 key
  unfold target body
  cases get : s.arena.bodies.val[x.id.val]? with
  | none => rfl
  | some b =>
    rcases (h.scopes _ _ get).kind with written|⟨t,_,pos⟩
    · simp [written]
    unfold AliasAt at pos
    omega

private theorem missing (h : familyChart z block s) (key : n.val = 0) (x : Place) :
    member s.arena keep x n = none := by
  unfold member
  cases eq : declared s.arena x.id n with
  | none => rfl
  | some j => have := (property h eq).1; omega

theorem receiver (h : familyChart z block s) {k : Nat} {r : graph.Node}
    (lt : k < z.count) (key : r.val = 2 + 3*k) :
    ∃ a u, s.arena.nodes.val[r.val]? = some a ∧ a.term = .Read u := by
  have len : s.arena.nodes.val.length = 2 + 3*z.count + (if block then 1 else 0) := h.nodes
  have get := List.getElem?_eq_getElem (show r.val < s.arena.nodes.val.length by omega)
  have pos := (h.terms _ _ get).1
  refine ⟨s.arena.nodes.val[r.val]'(by omega),?_⟩
  suffices ∃ u, s.arena.nodes.val[r.val]?.map (·.term) = some (.Read u) by
    obtain ⟨u,eq⟩ := this
    rw [get,Option.map_some] at eq
    exact ⟨u,get,Option.some.inj eq⟩
  rw [get,Option.map_some]
  generalize (s.arena.nodes.val[r.val]'(by omega)).term = t at pos ⊢
  generalize eq : r.val = j at pos
  cases pos <;> first | exact ⟨_,rfl⟩ | unfold Size.terms at eq; omega | omega

theorem safe_target (h : familyChart z block s) {t : graph.Node} {j : Nat}
    (pos : AliasAt z j t.val) (p : Path) (keep : graph.Instance → Bool) :
    ∃ e x, s.arena.nodes.val[t.val]? = some e ∧ shaped e.term = true ∧
      Denotes s.arena keep p t x ∧ ∀ y, x = some y → target s.arena y.id = none := by
  have len : s.arena.nodes.val.length = z.terms + (if block then 1 else 0) := h.nodes
  have small := alias_lt pos
  let e := s.arena.nodes.val[t.val]'(by omega)
  have get : s.arena.nodes.val[t.val]? = some e := List.getElem?_eq_getElem _
  have shape := (h.terms _ _ get).1
  generalize term : e.term = v at shape
  generalize key : t.val = k at shape
  cases shape with
  | literal | receiver | fallback | block =>
    rcases pos with ⟨_,eq⟩|⟨a,lt,_,eq⟩ <;> unfold Size.terms at small <;>
      try unfold Size.terms at key
    all_goals omega
  | @readZ n one =>
    have sp : Spine s.arena t t [] := .head get (by simp [term])
    refine ⟨_,_,by rw [←key]; exact get,by rw [term]; rfl,.path sp get,?_⟩
    intro y eq
    simp only [term,origin] at eq
    cases hit : lexical s.arena n p with
    | none => simp [hit] at eq
    | some x =>
      simp only [hit,Option.bind_some,follow,Option.map_some,Option.some.injEq] at eq
      subst y
      have done := endZ h one hit
      exact done
  | @dot a r m f lt rx memberKey _ =>
    obtain ⟨u,n,getR,read⟩ := receiver h lt rx
    have sp : Spine s.arena t r [m] :=
      .dot get term (.head getR (by simp [read]))
    refine ⟨_,_,by rw [←key]; exact get,by rw [term]; rfl,.path sp getR,?_⟩
    intro y eq
    simp only [read,origin] at eq
    cases hit : lexical s.arena n p <;> simp [hit,follow,missing h memberKey] at eq

theorem no_break (h : familyChart z block s) {v title}
    (get : ∃ a, body s.arena i = some a)
    (bad : Breaks s.arena keep i path title (some v)) : False := by
  obtain ⟨a,get⟩ := get
  have info := h.scopes _ _ get
  have clear : Breaks s.arena keep i path title none := by
    rcases info.kind with written|⟨t,kind,pos⟩
    · have rows : s.arena.rows.val.length = 2 := by
        simpa only [List.length_map,List.length_cons,List.length_nil] using
          congrArg List.length (show s.arena.rows.val.map (·.val) = [[],[0#usize]] from h.rows)
      have read := List.getElem?_eq_getElem (show a.output.val < s.arena.rows.val.length from
        by rw [rows]; have := info.out; omega)
      have args : s.arena.patterns.val[a.parameters.val]? = some (alloc.vec.Vec.new _) := by
        rw [info.args,h.patterns]
        rfl
      exact .ordinary get (w := true) (by rw [written]; rfl) args .nil read
    have tar : target s.arena i = some t := by simp [target,get,kind]
    obtain ⟨e,x,atT,shaped,denotes,stop⟩ :=
      safe_target h pos (inside s.arena keep i (outside s.arena i path)) keep
    have next : Chain s.arena keep [⟨i,outside s.arena i path⟩] (some t) x none := by
      cases x with
      | none => exact .left
      | some y => exact .ends (stop y rfl)
    exact .chain tar atT shaped (.hop tar (by simp) denotes next)
  cases breaks_same bad clear

theorem judges (h : familyChart z block s) {fs v} (run : Judges s.arena keep fs v) :
    v = .Admitted := by
  induction run with
  | done => rfl
  | pass _ _ _ ih => exact ih
  | fault bad =>
    cases bad with
    | body get _ violation => exact (no_break h ⟨_,get⟩ violation).elim

end RustM4.HostRules.DottedAdmission
