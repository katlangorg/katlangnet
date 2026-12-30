import Proofs.M4.SourceLoadRun
import Proofs.M4.FlagLoad

/-! Initialise the work history from the same parse, directive member,
resource table and discovery that produced the physical visit stack. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

theorem loader_word {o : Origin} {t : Slice U16} {a l names}
    (catalogue : Catalogue o.graph o.prelude o.ops)
    (found : graph.Graph.property o.graph o.prelude.directive = .ok a)
    (init : Loader.new o.graph (settings t o.doc o.profile a.name) o.table =
      .ok (l,{o.graph with names}))
    (embed : Words.Embeds o.graph.names names) :
    Words.Spells names l.directive (.text (RustM2.Encoding.units "load")) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,word,read⟩,_⟩,_⟩ := catalogue
  have same := Result.ok_injective (found.symm.trans (Admit.member read))
  rw [(loader_fields init).1]
  change Words.Spells names a.name _
  rw [same]
  exact embed _ _ word

def RootRegions : Prop :=
  ∀ t cap profile ops table, CallerTables.Fits ops (some table) →
    ∀ d, parser.parse t cap profile = .ok d → Separated t d →
      ∀ g h p v, Initial t d ops g h p v →
        ∀ root, d.root = some root → ∀ names, Words.Embeds v.names names →
          Discovery.Region g {v with names} root ∧ root.val < v.bodies.val.length

theorem Walking.initial {price : Nat} {o : Origin} {l g n tasks}
    (origin : SeparatedRoot) (regions : RootRegions)
    (beginning : Departure price o l g n tasks) : Walking price o l g [] tasks := by
  cases beginning with
  | @start t cap empty lowered root a reports prior names xs fit _ read clean stage _
      hit found _ init built scan linked w _ =>
    have entry := loader_word (o := o) (t := t) (l := prior) (names := names)
      stage.catalogue found init built.names
    obtain ⟨region,inside⟩ := regions t cap o.profile o.ops o.table fit o.doc read
      (origin t cap o.profile o.doc read clean) empty lowered o.prelude o.graph stage root hit
      names built.names
    have rows := ScanRows.of_scan (st := Imported.start root) (key := prior.directive)
      (xs := xs) region inside entry scan
    have noneLeft : PendingNodes empty [] := ⟨List.nodup_nil,by intro x mem; cases mem⟩
    have size : empty.nodes.val.length ≤ o.graph.nodes.val.length := by
      rw [(ParserRoom.offsets stage.first).nodes]
      exact Nat.zero_le _
    have pending := rows.prepend top noneLeft size
    rw [List.append_nil] at pending
    have ready : Walking price o prior {o.graph with names} [] (Loading.visits top xs.val) :=
      ⟨LoadedSoFar.start (o := o) (l := prior) (t := t) (key := a.name) (names := names)
        stage.catalogue init built linked,Registry.start init built,pending,entry⟩
    exact ready.work w

theorem plan_from_heads {price : Nat} (rate : Rate price) (cost : ScanRate price)
    (origin : SeparatedRoot) (regions : RootRegions)
    (known : ∀ o, Heads price o) : WalkPlan price := by
  dsimp only [WalkPlan]
  intro t cap profile ops table fit legal d read clean g h p v stage root a n hit found reports
    l names init built xs scan linked
  let o : Origin := ⟨v,Lowering.baseOf 0#usize g,d,profile,p,ops,table⟩
  let tasks := Loading.visits top xs.val
  have departure := @Departure.start price o t cap g h root a n l names xs
    fit legal read clean stage rfl hit found reports init built scan linked
  have plan := @Following.plan price o l {v with names} n tasks fit rate cost (known o)
    departure (fun w stack =>
      @Walking.initial price o {l with work := w} {v with names} n tasks origin regions
        (departure w stack))
  exact ⟨Following price o,plan⟩

end RustM4.SourceAdmission.SourceBranches
