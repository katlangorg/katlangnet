import Proofs.Fragment.Call
import Proofs.Names.Index

/-! The whole M2 syntax image, including a marked invalid head and a recovered trailing argument, before preflight. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {xs : List Action}

variable {t : raw.Tree} {b : raw.Body} {w : Parsed}

/-- Only the first collecting binder at a level stays collecting after
the multiple-collector fault. -/
def recovered : Bool → List syntax.Parameter → List syntax.Parameter
  | _, [] => []
  | seen, x::xs =>
    {x with collecting := !seen && x.collecting} :: recovered (seen || x.collecting) xs

theorem recovered_ok (seen : Bool) (ps : List syntax.Parameter)
    (few : collectors ps + seen.toNat ≤ 1) : recovered seen ps = ps := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨s,c⟩ := p
    have next : collectors ps + (seen || c).toNat ≤ 1 := by
      cases c <;> cases seen <;> simp [collectors] at few ⊢ <;> omega
    rw [recovered,ih _ next]
    cases c <;> cases seen <;> simp [collectors] at few ⊢

/-- Multiple collectors leave the ordinary group in place but mark the head as recovered. -/
def Committed (t : raw.Tree) (id : raw.Group) (a : syntax.Application) : Prop :=
  ∃ g c, t.groups.val[id.val]? = some g ∧ g.grouping = .Ordinary ∧ g.marker = none ∧
    g.public = false ∧ g.branches.val = [c] ∧ c.name = a.name ∧ c.public = false ∧
    c.marker = none ∧ c.recovered = decide (1 < collectors a.parameters.val) ∧
    Formals t c.parameters (recovered false a.parameters.val) ∧ ∃ n, Scope t c.body [] n ∧ Expression t false n a.body

theorem Committed.group {id : raw.Group} {a : syntax.Application} (g : Committed t id a) (few : collectors a.parameters.val ≤ 1) :
    Group t id a := by
  obtain ⟨obj,c,get,kind,mark,vis,cs,key,pub,head,recov,shape,row⟩ := g
  rw [recovered_ok _ _ (by simpa using few)] at shape
  exact ⟨obj,c,get,kind,mark,vis,cs,key,pub,head,by simpa [Nat.not_lt.mpr few] using recov,
    shape,row⟩

inductive ParsedRoot (t : raw.Tree) (b : raw.Body) : Parsed → Prop where
  | literal {n v s} :
    Scope t b [] n → Node t n (constant v) s s → ParsedRoot t b ⟨.Literal v,none⟩
  | call {id n a issue} :
    Scope t b [.Clauses id] n → Committed t id a →
    Supplied t n a.callee a.site a.arguments.val issue →
    ParsedRoot t b ⟨.Application a,issue⟩

theorem ParsedRoot.clean (h : ParsedRoot t b w) (ok : issueFor w = none) :
    Root t b w.worksheet := by
  cases h with
  | literal s e => exact .literal s e
  | @call id n a issue s g site =>
    have few : collectors a.parameters.val ≤ 1 := by
      by_contra! gt
      simp [issueFor,gt] at ok
    cases issue with
    | none => exact .call s (g.group few) site.clean
    | some loc => simp [issueFor,Nat.not_lt.mpr few] at ok

end

/-! A recovery rewrite replaces one binding at the checked position. All subsequent positions still refer to the same level. -/

section

variable {id : raw.Patterns} {v : Vec raw.Pattern} {t : raw.Tree} {idx : Usize}
  {a : raw.Pattern}

def withParams (t : raw.Tree) (id : raw.Patterns) (v : Vec raw.Pattern) : raw.Tree :=
  {t with patterns := write t.patterns id v}

def replaceBinding (t : raw.Tree) (id : raw.Patterns) (v : Vec raw.Pattern) (idx : Usize)
    (b : raw.Binding) := withParams t id (write v idx (.Bind b))

theorem rebind (list : t.patterns.val[id.val]? = some v) (site : v.val[idx.val]? = some a)
    (b : raw.Binding) :
    raw.Tree.rebind t id idx b = .ok (replaceBinding t id v idx b) := by
  have outer := update t.patterns id
  have inner' := update v idx
  simp only [alloc.vec.Vec.deref_mut] at outer inner'
  simp [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,outer,list,inner',site,
    replaceBinding,withParams,write]

theorem selected (list : t.patterns.val[id.val]? = some v) (site : v.val[idx.val]? = some a) :
    raw.Tree.pattern t id idx = .ok a := by
  simp [raw.Tree.pattern,raw.Tree.pattern_list,readAt,list,site]

def promoted (ps : List syntax.Parameter) (x : syntax.Parameter) :=
  {x with collecting := !(decide (0 < collectors ps)) && x.collecting}

theorem recovered_append (previous : Bool) (ps : List syntax.Parameter) (x : syntax.Parameter) :
    recovered previous (ps++[x]) =
      recovered previous ps ++
        [{x with collecting := !(previous || decide (0 < collectors ps)) && x.collecting}] := by
  induction ps generalizing previous with
  | nil => simp [recovered,collectors]
  | cons y ys ih =>
    simp only [List.cons_append,recovered,ih]
    cases y with
    | mk s c => cases c <;> cases previous <;> simp [collectors]

theorem promoted_last (ps : List syntax.Parameter) (x : syntax.Parameter) :
    recovered false (ps ++ [x]) = recovered false ps ++ [promoted ps x] := by
  simp [recovered_append,promoted]

end

/-! Each distinct parameter is interned from the exact source extent. A collecting marker changes the class tag but never changes name identity. -/

section

variable {k : Nat} {text : Text}

abbrev Inspection := parser.signatures.Head

structure ReadingHead (text : Text) (ps : List syntax.Parameter) (h : Inspection) : Prop where
  ordinary : h.facts.ordinary = true
  indexed : Names.Indexed h.names
  names : Names.Spelled text h.names ps
  symbols : h.shape.symbols.val.length = 1+2*ps.length
  first : h.first.val.length = ps.length
  noRepeated : h.repeated_collector = false
  metaOk : h.bad_meta = false

variable {ps : List syntax.Parameter} {h : Inspection} {x : syntax.Parameter}

theorem ReadingHead.excess (known : ReadingHead text ps h) :
    ReadingHead text ps {h with excess := true} :=
  ⟨known.ordinary,known.indexed,known.names,known.symbols,known.first,
    known.noRepeated,known.metaOk⟩

theorem inspect (known : ReadingHead text ps h) (site : NameAt text x.name)
    (miss : ident text x.name ∉ names text ps) (len : text.val.length ≤ 4096)
    (bound : ps.length < 4096) (binder : raw.Binder) (ok : binder ≠ .Meta) :
    ∃ r, parser.signatures.Head.bind h text ⟨x.name,binder⟩ true = .ok r ∧
      ReadingHead text (ps ++ [x]) r ∧ r.root = h.root ∧ r.excess = h.excess := by
  have huge := RustM2.room
  obtain ⟨k,id,c,get,symbol,_,valid,spelled⟩ := Names.next known.indexed known.names x
    site miss (by omega) (by omega)
  have size := known.symbols
  have count := known.first
  obtain ⟨v,push,eq⟩ := RustM2.push h.first binder (by omega)
  let tag := match binder with | .Collect _ => 1#usize | _ => 0#usize
  obtain ⟨w,add,more⟩ := RustM2.push h.shape.symbols tag (by omega)
  obtain ⟨r,last,total⟩ := RustM2.push w id (by simp [more];omega)
  cases binder with
  | Meta => contradiction
  | Fixed | Collect marker =>
    simp only [tag] at add
    rw [parser.signatures.Head.bind]
    cases prev : h.facts.first_binding with
    | none =>
      simp [get,symbol,push,add,last]
      exact ⟨known.ordinary,valid,spelled,by simp [total,more,size];omega,
        by simp [eq,count],known.noRepeated,known.metaOk⟩
    | some first =>
      by_cases earlier : x.name.start < first.start <;>
        simp [earlier,get,symbol,push,add,last] <;>
        exact ⟨known.ordinary,valid,spelled,by simp [total,more,size];omega,
          by simp [eq,count],known.noRepeated,known.metaOk⟩

end

end RustM3.Fragment
