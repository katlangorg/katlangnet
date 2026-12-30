import Proofs.M4.SourceHolderWindow

/-! Isolate the holder calculation on each document from changes
to the loader's worklist. At a fresh request the allocation budget
is charged against the exact document that was saved. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def RootScanSites :=
  ∀ t cap profile ops table, CallerTables.Fits ops (some table) →
    ∀ d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
      ∀ g h p v, Initial t d ops g h p v →
        ∀ root, d.root = some root → ∀ names, Words.Embeds v.names names →
          Region g {v with names} root → ∀ key xs,
            modules.discover.sites {v with names} key (Imported.start root) = .ok xs →
              NewSites g {v with names} xs

def AppendOutputs :=
  ∀ unit text doc (g arena : graph.Graph), Words.Indexed g.names → Lowering.Budget unit g text doc →
    lower.append unit text doc g = .ok (Lowering.baseOf unit g,arena) → NewOutputs g arena

def ChildScanSites :=
  ∀ g : graph.Graph, GraphAccess g → Words.Indexed g.names →
    ∀ cap profile (s : modules.source.Source),
      parser.parse (alloc.vec.Vec.deref s.text) cap profile = .ok s.tree →
        s.tree.diagnostics.errors.val = 0 →
        ∀ unit, Lowering.Budget unit g (alloc.vec.Vec.deref s.text) s.tree →
          ∀ arena root a left, Placed unit s g arena root a left →
            Region g (tag arena unit root a) root → ∀ key xs,
              modules.discover.sites (tag arena unit root a) key (Imported.start root) = .ok xs →
                NewSites g (tag arena unit root a) xs

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource}

theorem DirectSites.initial (one : SeparatedRoot) (roots : RootScanSites)
    (first : Departure price o l g n tasks) : DirectSites g tasks := by
  cases first with
  | @start t cap empty lowered root a reports prior names xs fit _ read clean stage eq
      hit found _ init built scan linked w _ =>
    obtain ⟨region,_⟩ := root_scan fit read (one t cap o.profile o.doc read clean)
      stage hit built.names
    have sites := roots _ _ _ _ _ fit _ read clean _ _ _ _ stage _ hit _ built.names
      region _ _ scan
    intro task mem url form m held
    obtain ⟨site,use,rfl⟩ := List.mem_map.mp mem
    apply sites site use url form m _ held
    rw [(ParserRoom.offsets stage.first).members]
    exact Nat.zero_le _

theorem DirectSites.issued (prior : DirectSites g (.Visit r.context r.literal :: todo))
    (nodes : PendingNodes g (.Visit r.context r.literal :: todo)) (access : GraphAccess g)
    (rate : Rate price) (cap : Capacity g (spare price l))
    (outputs : AppendOutputs) (children : ChildScanSites)
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g r item)
    (step : Issued l g r item k h out todo tasks) : DirectSites h tasks := by
  cases step with
  | unchanged same =>
    rw [same]
    exact fun y mem url form m held => prior.tail y mem url form m held
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    have region := ((ranges _ record).children depth count room nested text response v log)
      s sources saved clean low arena root a left put
    have space : Capacity g (spare price (sent l v) + 296) := by
      rw [sent_cost count log]
      exact cap
    obtain ⟨ready,amount⟩ := saved.budget clean rate space
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    subst h
    have fresh := outputs _ _ _ _ _ ready.indexed fit put.appended.1
    have holders := children _ access ready.indexed _ _ s read clean _ fit
      arena root a left put region _ _ scan
    exact prior.child nodes access.edges put.appended.2.2.1 put.tagged fresh region scan
      holders held out.errors

end RustM4.SourceAdmission.SourceBranches
