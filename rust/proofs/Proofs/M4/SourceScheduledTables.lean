import Proofs.M4.AcquiredWalk
import Proofs.M4.DeclaredOwners
import Proofs.M4.IdleFacts
import Proofs.M4.InitialLookup
import Proofs.M4.MemberSource
import Proofs.M4.MeterStorage
import Proofs.M4.OriginRank
import Proofs.M4.SourceScanPlan
import Proofs.M4.SourceWrittenPaths
import Proofs.M4.SourceScheduledTablesAcquire
import Proofs.M4.SourceScheduledTablesOrder
import Proofs.M4.SourceScheduledTablesRows
import Proofs.M4.SourceScheduledTablesSummary

/-! The first extension of the structure tables returns from every
admitted opening, with scheduled bodies and with imports. The summary
table covers each stored body, including one that is never enrolled. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches

namespace SourceScheduledTables

open RustM2 Lookup

variable {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes} {f : «structure».Facts}

private theorem blank (start : «structure».Facts.empty p = .ok f) :
    Filled f.recovered 0 ∧ Filled f.offered 0 ∧ Filled f.branch_names 0 ∧
      Filled f.candidates 0 := by
  obtain ⟨u,one,ok,size,_⟩ := Ownership.empty Unit
  obtain ⟨v,two,fine,none,_⟩ := Ownership.empty graph.Member
  unfold «structure».Facts.empty at start
  simp only [one,two,bind_ok] at start
  obtain ⟨_,_,start⟩ := returned start
  cases Result.ok_injective start
  exact ⟨⟨fine,by simp [none]⟩,⟨fine,by simp [none]⟩,⟨ok,by simp [size]⟩,⟨ok,by simp [size]⟩⟩

/-- One complete first extension, from its reads and the ownership of
all stored properties. -/
theorem extended (drawn : Drawn g s) (look : Lookups g s)
    (members : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < g.members.val.length)
    (reads : ∀ l ∈ s.levels.val, ∀ x ∈ l.occurrences.val, x.val < g.nodes.val.length)
    (owned : PropertyOwners.Listed g) (single : PropertyOwners.Distinct g)
    (once : (Census.owners p s).Nodup) (owner : p.owner.val < g.bodies.val.length)
    (math : p.math.val < g.bodies.val.length)
    (few : total occurrences s.levels.val ≤ g.nodes.val.length)
    (start : «structure».Facts.empty p = .ok f) :
    ∃ v, «structure».Facts.extend f g s = .ok v := by
  obtain ⟨rfl,empty,refs,declared⟩ := Idle.fresh start
  obtain ⟨recovered,offered,branches,candidates⟩ := blank start
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  obtain ⟨ys,table,size⟩ := summaries drawn f.summaries (by simp [empty])
  obtain ⟨zs,positions,_⟩ := Idle.references g.nodes f.references (by simp [refs])
  obtain ⟨o,created,room⟩ := Idle.offer_table g declared
  let before := {f with summaries := ys, references := zs, settled := false, offers := o}
  have init : Stored g before 0 0 0 := ⟨size,room,recovered,offered,branches,candidates⟩
  have fit := slots_fit owned single once
  have cap := g.members.property
  have wide := g.nodes.property
  have cost := visits_fit (List.nodup_cons.mp (List.nodup_cons.mp once).2).2
    fun i hit => drawn.levels ▸ drawn.order i hit
  have top := List.getElem?_eq_getElem owner
  have group := List.getElem?_eq_getElem math
  have base : slots g f.prelude.owner = (g.bodies.val[f.prelude.owner.val]).properties.val := by
    simp [slots,top]
  have module : slots g f.prelude.math = (g.bodies.val[f.prelude.math.val]).properties.val := by
    simp [slots,group]
  simp only [Census.owners,List.flatMap_cons,List.length_append,base,module] at fit
  obtain ⟨u,first,ok⟩ := published look top (members _ (List.getElem_mem owner)) init (by omega)
  obtain ⟨w,second,done⟩ := published look group (members _ (List.getElem_mem math)) ok (by omega)
  obtain ⟨v,rest⟩ := rounds look drawn.levels members reads (xs := s.order.val)
    (it := ⟨alloc.vec.Vec.deref s.order,0⟩) (by simp [Rest]) drawn.order done
    (by omega) (by omega) (by omega)
  refine ⟨v,?_⟩
  unfold before at first
  simp only [«structure».Facts.extend,table,bind_ok,uncurry_apply_pair,positions,created,zero,
    ite_true,first,second,core.slice.Slice.iter]
  exact rest

private theorem opened {l a old root} (run : katlang_kernel.begin l = .ok (a,old,root)) :
    a.program = l.program ∧ «structure».Facts.empty l.prelude = .ok a.facts := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,start,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,start⟩

/-- A distinct word for each name. Lookup results do not depend on it. -/
private def word (n : graph.Name) : KatLang.Ident := String.ofList (List.replicate n.val 'x')

private theorem distinct : Function.Injective word := by
  intro a b eq
  have same := congrArg List.length (String.ofList_injective eq)
  exact UScalar.eq_of_val_eq (by simpa using same)

private theorem visible (answers : Queries g s) (i : graph.Instance) (n : graph.Name)
    (low : i.val < g.bodies.val.length) : Halts (scope.Scopes.select s i n .Lexical) := by
  obtain ⟨_,_,_,_,_,same⟩ := answers word distinct .Lexical i low n
  exact ⟨_,(same _).mpr rfl⟩

end SourceScheduledTables

open SourceScheduledTables RustM2 Lookup Structural in
/-- `Facts.extend` returns on the actual opening of an admitted source. -/
theorem source_scheduled_tables (_ : OneDocument) (_ : LiveDeclarations) :
    ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
      ∀ d l i, parser.parse t cap profile = .ok d → d.root = some i →
        acquire t d profile ops policy inputs = .ok l →
        Acquired t d profile ops inputs l → Edges l.program → Entered l policy →
          ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
            FirstLookup l a.scopes → a.scopes.inferred.entries.val = [] →
              ∃ v, «structure».Facts.extend a.facts a.program a.scopes = .ok v := by
  intro t cap profile ops policy inputs _ _ d l _ read _ run image edges entered a _ opening first _
  obtain ⟨same,start⟩ := opened opening
  rw [same]
  obtain ⟨names,direct⟩ := acquired_names run
  obtain ⟨owned,single⟩ := PropertyOwners.acquisition_positions run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
  have shape : Shape l.program :=
    ⟨(image.reserved read ParserRoom.Meter.parser_storage).rows,direct⟩
  have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
      l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
    rintro b (hit | hit)
    · cases Option.some.inj (top.symm.trans hit)
      simp [kind]
    cases Option.some.inj (group.symm.trans hit)
    simp [other]
  have walk : ∀ i, l.root = some i → ∃ q d, Layout l.program q d ∧ Reach d (.Body i) := by
    intro i root
    obtain ⟨_,check,_,views⟩ := first_walk read image edges
    cases Result.ok_injective (check.symm.trans entered.2.2)
    obtain ⟨d,view,all,below,_⟩ := views i root
    obtain ⟨_,_,_,stored⟩ := image.position read root
    refine ⟨_,d,view,?_,300,below.mp rfl⟩
    rw [all]
    exact (Host.Storage.within ..).mpr (List.getElem?_eq_some_iff.mp stored).choose
  have rows := traced shape outside first.owners walk
  obtain ⟨levels,ranked⟩ := ordered_origins first.owners
  have drawn : Drawn l.program a.scopes :=
    ⟨levels,fun b hit => (edges.entries b hit).1,fun b hit => (edges.entries b hit).2.1,
      rows.rows,rows.order,ranked,visible first.queries⟩
  have look : Lookups l.program a.scopes := by
    refine ⟨first.tables.properties,?_,names⟩
    intro i n m hit
    obtain ⟨x,stored,_⟩ := (indexed_slots first.owners hit).2.1
    exact ⟨x,stored⟩
  exact extended drawn look edges.properties rows.uses owned single (Census.owners_once first.owners)
    (List.getElem?_eq_some_iff.mp top).choose (List.getElem?_eq_some_iff.mp group).choose
    (visited first.owners) start

end RustM4.Configured
