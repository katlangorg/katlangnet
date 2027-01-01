import Proofs.M4.SourceEnteringArms

/-! Addresses in a program that grows after its passes. The first load knows that no body
is an alias and that none has a parent, because no pass ran yet. An accepted program can
hold aliases, so here the stored handles of the earlier bodies are kept as such, and only
the bodies of a new document are read from its text. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel
open SourceAdmission SourceAdmission.SourceBranches SourceImage
open Absent (Wiring.Body Wiring.Nested)

/-- What the next appended document needs from the program. -/
structure Stored (g : graph.Graph) : Prop where
  empty : Ownership.containsRows g 0#usize []
  nested : Wiring.Nested g
  members : PropertyOwners.Listed g

variable {g h : graph.Graph} {unit : graph.Unit} {id : graph.Instance}
  {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem Stored.of (p : Registered g) : Stored g := ⟨p.empty,p.nested,p.members⟩

private theorem Stored.safe (prior : Stored g) (access : GraphAccess g) : Absent.Safe g := by
  obtain ⟨_,read,_⟩ := prior.empty
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,
    fun a mem => ⟨access.safe.opens a mem,access.safe.outputs a mem⟩,
    fun e mem => ⟨access.safe.terms e mem,access.safe.callees e mem⟩⟩

theorem Stored.mark {unit : Option graph.Unit} (prior : Stored g) (edit : Marked g h id unit) :
    Stored h := by
  obtain ⟨a,bodies,get,rfl,set⟩ := edit
  refine ⟨prior.empty,prior.nested,prior.members.1,?_⟩
  intro i b hit
  change bodies.val[i.val]? = some b at hit
  rw [set] at hit
  by_cases same : id.val = i.val
  · cases UScalar.eq_of_val_eq same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose] at hit
    cases Option.some.inj hit
    cases unit <;> exact prior.members.2 id a get
  rw [List.getElem?_set_ne same] at hit
  exact prior.members.2 _ _ hit

theorem Stored.splice {node holder} (prior : Stored g) (edit : Replacement g h node holder id) :
    Stored h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ⟨prior.empty,prior.nested,prior.members⟩
  | some m =>
    obtain ⟨p,members,read,rfl,set⟩ := edit
    refine ⟨prior.empty,prior.nested,prior.members.1,?_⟩
    intro i a hit k mem
    obtain ⟨q,get,owner⟩ := prior.members.2 _ _ hit k mem
    by_cases same : m.val = k.val
    · cases UScalar.eq_of_val_eq same
      cases Option.some.inj (get.symm.trans read)
      exact ⟨{p with body := id},by
        change members.val[m.val]? = _
        rw [set,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose],owner⟩
    exact ⟨q,by
      change members.val[k.val]? = _
      rw [set,List.getElem?_set_ne same,get],owner⟩

theorem Stored.append (prior : Stored g) (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) (keep : Preserved g h) :
    Stored h := by
  obtain ⟨xs,get,blank⟩ := prior.empty
  exact ⟨⟨xs,keep.2.2.2.2.1 _ _ get,blank⟩,lowered_lists read prior.nested index fit call,
    PropertyOwners.append _ _ _ _ prior.members _ call⟩

private theorem longer {α : Type} {xs ys : List α} (keep : Lowering.Keeps xs ys) :
    xs.length ≤ ys.length := by
  by_contra high
  have low := Nat.lt_of_not_le high
  exact absurd (List.getElem?_eq_some_iff.mp (keep _ _ (List.getElem?_eq_getElem low))).choose
    (Nat.lt_irrefl _)

/-- Every handle stays valid when a document is appended. -/
theorem Stored.addresses (prior : Stored g) (access : GraphAccess g)
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) (keep : Preserved g h)
    (linked : CoreView.Linked (Lowering.baseOf unit g) t d h)
    (space : Host.Storage.Space h []) : GraphAccess h := by
  have data := source_append_data read index fit access.edges call linked
  have listed : PropertyOwners.Listed h := PropertyOwners.append _ _ _ _ prior.members _ call
  have readable := (source_append_reads read index fit (prior.safe access) call).readable listed
  have lists := lowered_lists read prior.nested index fit call
  obtain ⟨wired,targets⟩ := lowered_wiring read access.edges.groups access.edges.members index fit
    call
  have old := access.edges
  have rows := longer keep.2.2.2.2.1
  have heads := longer keep.2.2.2.2.2.1
  have bodies := longer keep.2.2.1
  have nodes := longer keep.1
  refine ⟨⟨old.groups.trans_le heads,readable.properties,by simp [listed.1],space,le_rfl,?_,
    targets,?_,data.items,data.links,?_⟩,readable⟩
  · intro a mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    by_cases low : i < g.bodies.val.length
    · have same := keep.2.2.1 _ _ (List.getElem?_eq_getElem low)
      cases Option.some.inj (hit.symm.trans same)
      obtain ⟨one,two,three,four,five,six⟩ := old.entries _ (List.getElem_mem low)
      refine ⟨one.trans_le rows,two.trans_le rows,three.trans_le heads,fun p has => ?_,?_,
        fun x has => ⟨(six x has).1.trans_le bodies,(six x has).2.trans_le heads⟩⟩
      · have none := four p has
        rw [prior.members.1] at none
        exact absurd none (Nat.not_lt_zero _)
      generalize g.bodies.val[i].kind = kind at five ⊢
      cases kind <;> first | exact trivial | exact Nat.lt_of_lt_of_le five nodes
    have body := wired i a (Nat.le_of_not_lt low) hit
    refine ⟨readable.opens a mem,readable.outputs a mem,body.signature,by simp [body.parent],?_,
      body.arms⟩
    cases kind : a.kind
    case Alias => exact (body.head _ _ _ kind).elim
    all_goals exact trivial
  · intro e mem
    rcases data.terms e mem with source|fresh
    · exact .inl source
    generalize e.term = term at fresh ⊢
    cases fresh with
    | read => exact .inr ⟨_,rfl⟩
    | block valid => exact .inl (.ordinary valid)
    | call funId row => exact .inl (.ordinary ⟨funId,row⟩)
  intro ps seen p mem
  have edge := lists ps seen p mem
  cases shape : p.kind <;>
    simp [Absent.Wiring.EdgeAt,shape,Structural.subgroup,Structural.bare,
      Host.Storage.InRange] at edge ⊢ <;>
    first | assumption | exact old.groups.trans_le heads

end RustM4.Configured.SourceEntering
