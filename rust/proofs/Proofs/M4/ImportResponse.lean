import Proofs.M4.ImportPhase

/-! Composition for the actual Loader.accept. Charge the source only
after the length check. Neither the placement budget nor a site scan
is needed for any of the four refusal paths. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {rs : List Resource} {base g : graph.Graph} {l : Loader} {r : Request}
  {units : List graph.Unit} {todo : List Step} {text : Text}
  {w : List U16} {item : Resource} {room : Room}

private theorem length_eq (text : Text) :
    Slice.len (alloc.vec.Vec.deref text) = alloc.vec.Vec.len text := by
  apply UScalar.eq_of_val_eq
  simp

set_option maxHeartbeats 850000 in
theorem response (files : Files rs l.capacity l.profile base l.state g units)
    (last : ∃ prior, l.state.requests.val = prior ++ [r.target.url] ∧
      (l.state.sources.val.map (·.url)).Sublist prior)
    (stack : Stack l.work todo) (active : l.active.val[r.target.index.val]? = some false)
    (which : Resources.Match g.names rs w r.target)
    (atIndex : rs[r.target.index.val]? = some item) (source : item.response = .Source text)
    (nest : Loading.nested l.profile r (some room)) (holder : heldAt g r)
    (limit : l.limits.aggregate.val < Usize.max) (enough : Enough l g r room text todo)
    (n : reports.Reports) : Responds rs base l g n r room text units todo := by
  by_cases len : text.val.length ≤ 2097152
  case neg =>
    have long := Nat.lt_of_not_ge len
    obtain ⟨out,run,report⟩ := too_long (text := alloc.vec.Vec.deref text) l g n r room
      (by simpa only [RustM2.deref_val] using long)
    rw [length_eq] at report
    exact ⟨_,_,_,_,_,run,.length long report,files.missing,stack⟩
  by_cases pay : l.state.aggregate.val + text.val.length ≤ l.limits.aggregate.val
  case neg =>
    obtain ⟨out,run,report⟩ := too_much (l := l) (text := alloc.vec.Vec.deref text)
      g n r room (by simpa only [RustM2.deref_val] using len) limit
      (by simpa only [RustM2.deref_val] using pay)
    rw [length_eq] at report
    exact ⟨_,_,_,_,_,run,.aggregate len pay report,files.missing,stack⟩
  have space : l.state.sources.val.length < Usize.max := by
    obtain ⟨prior,eq,before⟩ := last
    have le := before.length_le
    rw [List.length_map] at le
    have fit : l.state.requests.val.length ≤ Usize.max := by simp
    rw [eq,List.length_append,List.length_singleton] at fit
    omega
  obtain ⟨site,atSite⟩ := origin l holder
  obtain ⟨tree,v,read,insert,result⟩ := accept (text := text) n room len limit pay space atSite
  let s := received r text tree site
  have saved : Saved l g r room text s v := ⟨len,pay,atSite,read,rfl,insert⟩
  have atUnit := (added (text := text) space insert).1
  have loggedFiles := files.received (s := s) (text := text) last space insert
    (parsed_source which atIndex source nest read) rfl rfl
  by_cases clean : tree.diagnostics.errors.val = 0
  case neg =>
    obtain ⟨out,run,report⟩ := refusal (logged l text v) n r.site (.Invalid (next l))
    simp only [ite_eq_right clean,run,bind_ok,uncurry_apply_pair] at result
    exact ⟨_,_,_,_,_,result,.invalid saved clean report,loggedFiles.missing,stack⟩
  rw [ite_eq_left clean] at result
  by_cases fits : within s room.height
  case neg =>
    obtain ⟨mid,out,relayed,run,report⟩ := too_deep (l := logged l text v) atUnit fits g n r
    exact ⟨_,_,_,_,_,result.trans run,.deep saved clean fits relayed report,
      loggedFiles.missing,stack⟩
  obtain ⟨left,ready,chain,discover⟩ := enough s v saved clean fits
  have rooted := Option.isSome_iff_ne_none.mp (ParserRoom.clean_root read clean)
  obtain ⟨h,root,a,put⟩ := place (s := s) (next l) read rooted ready chain
  obtain ⟨xs,scan,capacity⟩ := discover h root a put
  obtain ⟨k,out,held,run,relayed,cost,state,order,_,prepared⟩ :=
    put.schedule (l := logged l text v) (r := r) atUnit rfl loggedFiles.history active fits
      stack scan capacity n
  refine ⟨_,_,_,_,_,result.trans run,
    .entered saved clean fits put prepared relayed cost scan state,?_,order⟩
  rw [state]
  exact loggedFiles.install atUnit rfl put

end RustM4.SourceImage.Imported
