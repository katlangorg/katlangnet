import Proofs.M4.SourceSelectingRoles

/-! The questions of the walk about one use leave the system alone, and an
edge tells only registered guards. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement Access.Root

variable {g : graph.Graph} {N : Nat} {c : signature.Selection} {r : signature.roles.References}

/-- A question about a use leaves the system alone. -/
def Asks (c : signature.Selection) (p : Bool × signature.Selection × budget.Meter) : Prop :=
  p.2.1.system = c.system

theorem blocks_asks (n : graph.Node) (m : budget.Meter) :
    Returns (Asks c) (signature.roles.Selection.blocks c g r n m) := by
  intro p run
  unfold signature.roles.Selection.blocks at run
  obtain ⟨a,_,run⟩ := returned run
  cases a with
  | none => cases Result.ok_injective run; rfl
  | some raw =>
    obtain ⟨b,_,run⟩ := returned run
    cases b with
    | none => cases Result.ok_injective run; rfl
    | some place =>
      obtain ⟨b,_,run⟩ := returned run
      cases b with
      | false => cases Result.ok_injective run; rfl
      | true =>
        obtain ⟨o,_,run⟩ := returned run
        cases o with
        | none => cases Result.ok_injective run; rfl
        | some i =>
          obtain ⟨o,_,run⟩ := returned run
          cases o with
          | none => cases Result.ok_injective run; rfl
          | some ps =>
            obtain ⟨b,_,run⟩ := returned run
            cases b with
            | false => cases Result.ok_injective run; rfl
            | true =>
              obtain ⟨o,_,run⟩ := returned run
              cases o with
              | some b => cases Result.ok_injective run; rfl
              | none =>
                obtain ⟨⟨_,_⟩,_,run⟩ := returned run
                obtain ⟨⟨_,_⟩,_,run⟩ := returned run
                cases Result.ok_injective run
                rfl

private theorem lifts_asks (n : graph.Node) (m : budget.Meter) :
    Returns (Asks c) (signature.roles.Selection.lifts c g r n m) := by
  intro p run
  unfold signature.roles.Selection.lifts at run
  obtain ⟨a,_,run⟩ := returned run
  cases a with
  | none => cases Result.ok_injective run; rfl
  | some raw =>
    obtain ⟨b,_,run⟩ := returned run
    dsimp only at run
    split at run
    case isFalse => cases Result.ok_injective run; rfl
    obtain ⟨d,_,run⟩ := returned run
    cases d with
    | none => cases Result.ok_injective run; rfl
    | some i =>
      obtain ⟨e,_,run⟩ := returned run
      cases e with
      | none => cases Result.ok_injective run; rfl
      | some ps =>
        obtain ⟨b,_,run⟩ := returned run
        cases b with
        | false => cases Result.ok_injective run; rfl
        | true =>
          obtain ⟨⟨b,d,u⟩,ask,run⟩ := returned run
          have same := blocks_asks (c := c) n m _ ask
          cases Result.ok_injective run
          exact same

theorem breaks_asks (n : graph.Node) (slot : signature.Role) (m : budget.Meter) :
    Returns (Asks c) (signature.roles.Selection.breaks_positions c g r n slot m) := by
  intro p run
  unfold signature.roles.Selection.breaks_positions at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  cases b with
  | true => cases Result.ok_injective run; rfl
  | false =>
    obtain ⟨o,_,run⟩ := returned run
    dsimp only at run
    split at run
    case isTrue => cases Result.ok_injective run; rfl
    obtain ⟨b,_,run⟩ := returned run
    cases b with
    | true => cases Result.ok_injective run; rfl
    | false =>
      obtain ⟨b,_,run⟩ := returned run
      cases b with
      | true => cases Result.ok_injective run; rfl
      | false => exact lifts_asks (c := c) n m _ run

private theorem receiver_asks (n : graph.Node) (slot : signature.Role) (b : Bool) (m : budget.Meter) :
    Returns (Asks c) (signature.roles.Selection.receiver_known c g r n slot b m) := by
  intro p run
  unfold signature.roles.Selection.receiver_known at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨term,d⟩,_,run⟩ := returned run
  cases d with
  | true => cases Result.ok_injective run; rfl
  | false =>
    cases b with
    | true => cases Result.ok_injective run; rfl
    | false =>
      obtain ⟨b,_,run⟩ := returned run
      cases b with
      | false => cases Result.ok_injective run; rfl
      | true =>
        obtain ⟨o,_,run⟩ := returned run
        dsimp only at run
        split at run
        · cases Result.ok_injective run; rfl
        obtain ⟨⟨b,d,u⟩,ask,run⟩ := returned run
        have same := breaks_asks (c := c) n slot m _ ask
        cases Result.ok_injective run
        exact same

/-- What a dot edge tells: its guards are registered equations. -/
def Tells (N : Nat) (c : signature.Selection) (p : signature.roles.Edge × signature.Selection × budget.Meter) :
    Prop :=
  p.2.1.system = c.system ∧ Under N p.1.receiver ∧ Below N p.1.args.guard

private theorem neutral_tells (o : Option signature.Key) : Returns (fun e => Under N e.receiver ∧ Below N e.args.guard)
    (signature.roles.neutral o) := by
  intro e run
  unfold signature.roles.neutral at run
  obtain ⟨a,make,run⟩ := returned run
  cases Result.ok_injective make
  cases Result.ok_injective run
  exact ⟨fun k eq => (by cases eq),.none'⟩

set_option maxHeartbeats 1000000 in
theorem edge_tells (h : Wired N c.system) (n x : graph.Node) (call : graph.Node × Option graph.Rows)
    (m : budget.Meter) : Returns (Tells N c) (signature.roles.Selection.edge c g r n x call m) := by
  intro p run
  unfold signature.roles.Selection.edge at run
  obtain ⟨z,args⟩ := call
  dsimp only at run
  obtain ⟨route,_,run⟩ := returned run
  obtain ⟨⟨way,unsure⟩,_,run⟩ := returned run
  obtain ⟨⟨d,o⟩,ask,go⟩ := returned run
  have told : d = c ∧ Below N o := by
    cases unsure with
    | false => cases Result.ok_injective ask; exact ⟨rfl,.none'⟩
    | true =>
      obtain ⟨o,link,ask⟩ := returned ask
      cases Result.ok_injective ask
      exact ⟨rfl,link_below h _ _ link⟩
  obtain ⟨rfl,low⟩ := told
  have plain : ∀ (o : Option signature.Key) p, (do
      let e ← signature.roles.neutral o
      Result.ok (e,d,m)) = .ok p → Tells N d p := by
    intro o p run
    obtain ⟨e,make,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,neutral_tells o e make⟩
  have deep : ∀ (k : signature.roles.Slots) (b : Bool) p, (do
      let input ← signature.roles.role b o
      let (known,self2,meter1) ← signature.roles.Selection.receiver_known d g r x input unsure m
      let a ← signature.roles.arguments k o 1#usize known
      Result.ok (({receiver := input, args := a, guard := o, decisive := true} : signature.roles.Edge),self2,meter1)) =
        .ok p → Tells N d p := by
    intro k b p run
    obtain ⟨input,role,run⟩ := returned run
    obtain ⟨⟨known,e,u⟩,ask,run⟩ := returned run
    obtain ⟨a,make,run⟩ := returned run
    cases Result.ok_injective make
    cases Result.ok_injective run
    exact ⟨receiver_asks (c := d) x input unsure m _ ask,role_under low b _ role,low⟩
  have far : ∀ p, (do
      let o1 ← signature.roles.References.callable r g z
      let kind ← signature.roles.slots g o1
      let b1 ← signature.roles.position kind 0#usize true
      let input ← signature.roles.role b1 o
      let (known,self2,meter1) ← signature.roles.Selection.receiver_known d g r x input unsure m
      let a ← signature.roles.arguments kind o 1#usize known
      Result.ok (({receiver := input, args := a, guard := o, decisive := true} : signature.roles.Edge),self2,meter1)) =
        .ok p → Tells N d p := by
    intro p run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact deep _ _ p run
  have near : ∀ p, (match way with
      | .Pending => do let e ← signature.roles.neutral none; Result.ok (e,d,m)
      | .Declared _ => do
        let o ← signature.roles.References.callable r g n
        let s ← signature.roles.slots g o
        let a ← signature.roles.arguments s none 0#usize true
        Result.ok (({receiver := signature.Role.Callable, args := a, guard := none, decisive := false} :
          signature.roles.Edge),d,m)
      | .BranchOnly _ => do let e ← signature.roles.neutral none; Result.ok (e,d,m)
      | .Failure => do let e ← signature.roles.neutral none; Result.ok (e,d,m)
      | .Intrinsic _ _ => do
        let r ← signature.roles.role true o
        let a ← signature.roles.arguments signature.roles.Slots.Neutral none 0#usize true
        Result.ok (({receiver := r, args := a, guard := o, decisive := true} : signature.roles.Edge),d,m)
      | .Extension _ =>
        if unsure then do
          let b ← signature.roles.decisive g r z args
          if b then do
            let o1 ← signature.roles.References.callable r g z
            let kind ← signature.roles.slots g o1
            let b1 ← signature.roles.position kind 0#usize true
            let input ← signature.roles.role b1 o
            let (known,self2,meter1) ← signature.roles.Selection.receiver_known d g r x input unsure m
            let a ← signature.roles.arguments kind o 1#usize known
            Result.ok (({receiver := input, args := a, guard := o, decisive := true} : signature.roles.Edge),self2,meter1)
          else do let e ← signature.roles.neutral o; Result.ok (e,d,m)
        else do
          let o1 ← signature.roles.References.callable r g z
          let kind ← signature.roles.slots g o1
          let b1 ← signature.roles.position kind 0#usize true
          let input ← signature.roles.role b1 o
          let (known,self2,meter1) ← signature.roles.Selection.receiver_known d g r x input unsure m
          let a ← signature.roles.arguments kind o 1#usize known
          Result.ok (({receiver := input, args := a, guard := o, decisive := true} : signature.roles.Edge),self2,meter1)) =
        .ok p → Tells N d p := by
    intro p run
    cases way with
    | Pending => exact plain _ p run
    | BranchOnly _ => exact plain _ p run
    | Failure => exact plain _ p run
    | Declared _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨a,make,run⟩ := returned run
      cases Result.ok_injective make
      cases Result.ok_injective run
      exact ⟨rfl,fun k eq => (by cases eq),.none'⟩
    | Intrinsic _ _ =>
      obtain ⟨_,role,run⟩ := returned run
      obtain ⟨a,make,run⟩ := returned run
      cases Result.ok_injective make
      cases Result.ok_injective run
      exact ⟨rfl,role_under low _ _ role,.none'⟩
    | Extension _ =>
      cases unsure with
      | false => exact far p run
      | true =>
        obtain ⟨b,_,run⟩ := returned run
        cases b with
        | true => exact far p run
        | false => exact plain _ p run
  cases unsure with
  | false => exact near p go
  | true =>
    change (if core.option.Option.is_none o then _ else _) = _ at go
    split at go
    · exact plain _ p go
    · exact near p go

end RustM4.Configured.SourceSelecting
