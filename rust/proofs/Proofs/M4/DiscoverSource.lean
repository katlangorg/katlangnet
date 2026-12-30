import Proofs.M4.DiscoverPreserve

/-! Initial scan through the actual acquisition boundary. The size of
the lowered source supplies the machine limit. No reserve for native
bodies, resource names or the later recovery slot enters this count. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured Configured.Absent ParserRoom Imported

variable {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {ops : Slice prelude.Operation} {table : modules.source.Inputs} {g h v : graph.Graph}
  {p : prelude.Prelude} {root : graph.Instance}

private theorem readable (stage : Initial t d ops g h p v)
    (read : parser.parse t cap profile = .ok d) : Readable h := by
  obtain ⟨_,tab,change⟩ := before_members stage read
  have list := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  exact (change.holds (tab.safe (offsets stage.first) (Extent.indices read))).readable list

theorem initial_scan (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops none) (policy : budget.Policy) (count : Covered h root (size h))
    {names} (words : Words.Embeds v.names names) (key : graph.Name) :
    ∃ xs : Sites, modules.discover.sites {v with names} key (start root) = .ok xs ∧
      xs.val.length ≤ size h := by
  obtain ⟨links,safe⟩ := addresses stage read fit policy
  have stored := count.kept stage.ready.holds (readable stage read)
  have extend : Preserved v {v with names} :=
    ⟨fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,fun _ _ => id,
      words,rfl⟩
  have transport := Unloaded.readable safe names
  obtain ⟨_,slots,plan,bound⟩ := (stored.kept extend safe).compact transport
  have width := RustM3.Driver.platform
  have cap := (lowered_size stage read).trans (small read)
  obtain ⟨xs,run,len⟩ := bounded (Unloaded.extended words links) transport key (start root) plan
    (by omega)
  exact ⟨xs,run,len.trans bound⟩

theorem local_entry (read : parser.parse t cap profile = .ok d)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (skip : ∀ g h p v, Initial t d ops g h p v → SkipsFetch v p d)
    (written : ∀ root, d.root = some root → ∀ g h p v, Initial t d ops g h p v →
      Covered h root (size h)) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ l.modules.requests.val = [] ∧
      Unloaded.EntryResult l policy := by
  apply Unloaded.quiet_start read data policy skip
  intro root hit g h p v stage a _ names words _
  obtain ⟨xs,run,_⟩ := initial_scan stage read (Unloaded.without_resources data) policy
    (written root hit g h p v stage) words a.name
  exact ⟨xs,run⟩

end RustM4.SourceImage.Discovery
