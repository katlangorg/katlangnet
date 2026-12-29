import Proofs.Witnesses
import Proofs.Examples
import Proofs.EarlyExit
import Proofs.Bytes
import Proofs.ExecutionCases
import Proofs.MetaDuplicate
import Proofs.ProductionWitness
import Proofs.ClauseWitness
import Proofs.ProjectionWitness
import Proofs.FromSource
import Proofs.TraceReports
import Proofs.RunCoverage
import Proofs.Host
import Proofs.LiteralOrigin
import Proofs.M4.Entry
import Proofs.M4.FixedMiss
import Proofs.M4.FixedGain
import Proofs.M4.GainAnswer
import Proofs.M4.GraceReason
import Proofs.M4.GainExample
import Proofs.M4.Origins
import Proofs.M4.ClosedRows
import Proofs.M4.FixedLists
import Proofs.M4.SpliceSite
import Proofs.M4.ActualRows
import Proofs.M4.CallerTables
import Proofs.M4.ClauseRequest
import Proofs.M4.DotExposure
import Proofs.M4.ReachedRows
import Proofs.M4.PublicationDecision
import Proofs.M4.DataSubmission
import Proofs.M4.SubmittedMeter
import Proofs.M4.UnusedConflict
import Proofs.M4.EarlierHead
import Proofs.M4.AliasChecked
import Proofs.M4.RegionPair
import Proofs.M4.SharedBill
import Proofs.M4.MovedRow
import Proofs.M4.SourceGate
import Proofs.M4.SourceWorksheet
import Proofs.M4.PendingOffer
import Proofs.M4.SourceCutoff
import Proofs.M4.Threshold
import Proofs.M4.ClauseWrapper
import Proofs.M4.ContextPair
import Lean

/-! Inspect transitive dependencies of each public claim, including the loop. -/

#print axioms RustBinder.total
#print axioms RustBinder.none_fixed
#print axioms RustBinder.some_collects
#print axioms RustBinder.validate
#print axioms RustBinder.every_slice
#print axioms RustBinder.signature_bridge
#print axioms RustBinder.parameter_level
#print axioms RustBinder.fixed_gate
#print axioms RustBinder.collecting_gate
#print axioms RustBinder.accepts_eq
#print axioms RustBinder.level_count
#print axioms RustBinder.signature_gate
#print axioms RustBinder.signature_count
#print axioms RustBinder.parameter_count
#print axioms RustBinder.allocate_eq
#print axioms RustBinder.plan_checked
#print axioms RustBinder.plan_total
#print axioms RustBinder.plan_valid
#print axioms RustBinder.gate_eq
#print axioms RustBinder.production_gate
#print axioms RustBinder.rejected
#print axioms RustBinder.outside
#print axioms RustBinder.source_at
#print axioms RustBinder.source_agrees
#print axioms RustBinder.level_sources
#print axioms RustBinder.accepted_plan
#print axioms RustBinder.allocation
#print axioms RustBinder.gate_and_sources
#print axioms RustBinder.bind_level
#print axioms RustBinder.structural_heads
#print axioms RustBinder.collecting_minimum_arity
#print axioms RustBinder.zero_rejections
#print axioms RustBinder.invalid_layout
#print axioms RustBinder.lone_collector

/-! The historical outside-domain dichotomy is false once syntax is mandatory before the execution limit. Its counterexample and the positive M2 guarantee are both kernel-checked at this root. -/

example : RustM3.Total RustM3.Grammar.language := RustM3.source_parser
example : RustM3.Complete RustM3.Grammar.language := RustM3.source_complete
example : RustM3.Acceptance RustM3.Grammar.language := RustM3.source_acceptance
example : RustM3.Rejection RustM3.Grammar.language := RustM3.source_rejection
example : RustM3.Location.ReportPositions := RustM3.Provenance.report_positions
example : RustM3.RunCoverage := RustM3.run_coverage
example : RustM3.Host.HostReports := RustM3.Host.reports
example : RustM3.Origin.LiteralSources := RustM3.Origin.origins
example : RustM2.SupplyBinding := RustM2.supply_binding
example : RustM2.InvalidLayout := RustM2.invalid_layout
example : RustM2.Coordinates := RustM2.coordinates
example : RustM2.SourceObservation := RustM2.source_observation
example : RustM3.Fragment.Preservation := RustM3.Fragment.preservation
example : RustM3.Projection.Exact := RustM3.Projection.exact_view
example : RustM3.Projection.Classified := RustM3.Projection.classification
example : ¬ RustM2.ExactDomain := RustM3.Fragment.retired_dichotomy

example : RustM3.Projection.Comparison := RustM3.Projection.projected_classification
example : RustM4.AdmissionErrors := RustM4.admission_errors
example : RustM4.SourcedGroups := RustM4.sourced
example : RustM4.UniqueClauseView := RustM4.unique_clause_view
example : RustM4.SourceGuards := RustM4.source_guards
example : RustM4.IncomingTokens := RustM4.incoming_tokens
example : RustM4.ZeroSupply := RustM4.zero_supply
example : RustM4.StoredRepresentations := RustM4.stored_representations
example : RustM4.SelectionRule := RustM4.selection_rule
example : RustM4.LiftingPlans := RustM4.lifting_plans
example : RustM4.PhysicalOwners := RustM4.physical_owners
example : RustM4.ExposureRounds := RustM4.exposure_rounds
example : RustM4.AccessReports := RustM4.access_reports
example : RustM4.ExposureSetup := RustM4.exposure_setup
example : RustM4.OuterLookup := RustM4.outer_lookup
example : RustM4.RowOwnership := RustM4.row_ownership
example : RustM4.EagerLookup := RustM4.eager_lookup
example : RustM4.ProviderOrder := RustM4.provider_order
example : RustM4.SignatureReads := RustM4.signature_reads
example : RustM4.GroundedSelection := RustM4.grounded_selection
example : RustM4.LinkDomain := RustM4.link_domain
example : RustM4.CompleteGuards := RustM4.complete_guards
example : RustM4.StructuralChildren := RustM4.structural_children
example : RustM4.StructuralBudget := RustM4.structural_budget
example : RustM4.RegisteredLevels := RustM4.registered_levels
example : RustM4.ParentOrder := RustM4.parent_order
example : RustM4.HostBounds := RustM4.host_bounds
example : RustM4.HostPreflight := RustM4.host_preflight
example : RustM4.HostTree.StructuralAgreement := RustM4.HostTree.structural_agreement
example : RustM4.HostVerdict := RustM4.host_verdict
example : RustM4.SubmissionVerdict := RustM4.submission_verdict
example : RustM4.IntrinsicMiss := RustM4.intrinsic_miss
example : RustM4.HostLiteral := RustM4.host_literal
example : RustM4.LiteralRecords := RustM4.literal_records
example : RustM4.AdmittedExecution := RustM4.admitted_execution

#print axioms RustM4.stored_representations
#print axioms RustM4.Written.public_blocks
#print axioms RustM4.Written.fromStored
#print axioms RustM4.Written.agrees
#print axioms RustM4.Duplicate.within
#print axioms RustM4.Host.before_identification
#print axioms RustM4.Structural.loop
#print axioms RustM4.Structural.literal
#print axioms RustM4.Structural.limit
#print axioms RustM4.Structural.height
#print axioms RustM4.Structural.reused
#print axioms RustM4.Structural.discovered
#print axioms RustM4.selection_rule
#print axioms RustM4.lifting_plans
#print axioms RustM4.Lifting.selected_plans
#print axioms RustM4.Lifting.refused
#print axioms RustM4.Lifting.trace
#print axioms RustM4.Lifting.plan
#print axioms RustM4.Votes.record
#print axioms RustM4.Votes.solved
#print axioms RustM4.Votes.cutoff
#print axioms RustM4.Resources.move
#print axioms RustM4.Applied.join
#print axioms RustM4.Applied.all
#print axioms RustM4.Applied.input_clean
#print axioms RustM4.Equations.formed
#print axioms RustM4.Equations.emit
#print axioms RustM4.Equations.collect
#print axioms RustM4.Equations.references
#print axioms RustM4.Support.one
#print axioms RustM4.Support.initial
#print axioms RustM4.Support.reduced
#print axioms RustM4.Support.split_at
#print axioms RustM4.Support.prune
#print axioms RustM4.Support.frontier
#print axioms RustM4.Rounds.batch
#print axioms RustM4.Rounds.stopped
#print axioms RustM4.Rounds.install
#print axioms RustM4.Rounds.snapshot
#print axioms RustM4.Rounds.gate_test
#print axioms RustM4.Rounds.settle
#print axioms RustM4.Rounds.Law.linked
#print axioms RustM4.Rounds.Law.reference
#print axioms RustM4.Rounds.progress
#print axioms RustM4.Rounds.termination
#print axioms RustM4.Rounds.Law.simultaneous
#print axioms RustM4.Rounds.Law.terminates
#print axioms RustM4.Rounds.Law.cause
#print axioms RustM4.Transport.publish
#print axioms RustM4.Transport.transports
#print axioms RustM4.Transport.carries
#print axioms RustM4.Spread.call
#print axioms RustM4.Spread.spread
#print axioms RustM4.Spread.occurrence
#print axioms RustM4.Spread.insert
#print axioms RustM4.Forwarding.generated
#print axioms RustM4.Forwarding.emit
#print axioms RustM4.Lifting.selected_use
#print axioms RustM4.Applied.performed_use
#print axioms RustM4.Forwarding.register
#print axioms RustM4.Forwarding.installed_source
#print axioms RustM4.Access.depth
#print axioms RustM4.Access.accepts
#print axioms RustM4.Access.from_graph
#print axioms RustM4.Access.solve
#print axioms RustM4.Access.dispatch
#print axioms RustM4.Access.include_one
#print axioms RustM4.Access.Frontier.fixed
#print axioms RustM4.Access.sort
#print axioms RustM4.Access.before
#print axioms RustM4.Access.merge
#print axioms RustM4.Access.solve_members
#print axioms RustM4.Access.classified
#print axioms RustM4.Access.root_inputs
#print axioms RustM4.Access.needed
#print axioms RustM4.Access.mapped
#print axioms RustM4.Access.refusal
#print axioms RustM4.Access.Mapped.checked
#print axioms RustM4.Access.Judgment.derive
#print axioms RustM4.Access.Judgment.both
#print axioms RustM4.Access.Judgment.Witness.attained
#print axioms RustM4.exposure_rounds
#print axioms RustM4.physical_owners
#print axioms RustM4.Access.Judgment.Witness.served
#print axioms RustM4.Access.Judgment.Witness.unserved
#print axioms RustM4.access_reports
#print axioms RustM4.Access.visible
#print axioms RustM4.Access.derived
#print axioms RustM4.Access.disclosed
#print axioms RustM4.Access.ordered_notices
#print axioms RustM4.Access.permits
#print axioms RustM4.Access.checked_notices
#print axioms RustM4.Access.flag_loop
#print axioms RustM4.Access.requirements
#print axioms RustM4.exposure_setup
#print axioms RustM4.Access.Unused.initialize
#print axioms RustM4.Access.originate
#print axioms RustM4.Access.parameter
#print axioms RustM4.Access.captured
#print axioms RustM4.Access.parameter_path
#print axioms RustM4.Access.Collecting.initial
#print axioms RustM4.Access.allocate_key
#print axioms RustM4.outer_lookup
#print axioms RustM4.row_ownership
#print axioms RustM4.Ownership.start
#print axioms RustM4.Ownership.register
#print axioms RustM4.Ownership.register_signature
#print axioms RustM4.Ownership.property_list
#print axioms RustM4.Ownership.unique_names
#print axioms RustM4.Ownership.no_input
#print axioms RustM4.eager_lookup
#print axioms RustM4.Ownership.queue_branches
#print axioms RustM4.Ownership.queue_children
#print axioms RustM4.Ownership.child_order
#print axioms RustM4.Ownership.child_step
#print axioms RustM4.Ownership.visit
#print axioms RustM4.Ownership.revisited
#print axioms RustM4.Ownership.enroll_level
#print axioms RustM4.Ownership.one_event
#print axioms RustM4.Ownership.consumes
#print axioms RustM4.Ownership.traverse
#print axioms RustM4.Ownership.construct_scopes
#print axioms RustM4.Ownership.construct_before_inspection
#print axioms RustM4.Ownership.Deferred.reserve
#print axioms RustM4.Ownership.Deferred.module_bit
#print axioms RustM4.Ownership.inspection_keeps_sites
#print axioms RustM4.Ownership.returned_origins
#print axioms RustM4.Ownership.empty_origins
#print axioms RustM4.Ownership.eager_lookup
#print axioms RustM4.Ownership.Leaf.bounded
#print axioms RustM4.Ownership.Sample.constructed
#print axioms RustM4.Ownership.update
#print axioms RustM4.Ownership.completed
#print axioms RustM4.Ownership.ready_heads
#print axioms RustM4.Lookup.fromScopes
#print axioms RustM4.Lookup.search
#print axioms RustM4.Lookup.dot
#print axioms RustM4.Lookup.opened
#print axioms RustM4.Lookup.gain
#print axioms RustM4.Lookup.resolve
#print axioms RustM4.Lookup.full_lookup
#print axioms RustM4.provider_order
#print axioms RustM4.Lookup.unwind
#print axioms RustM4.Lookup.head_step
#print axioms RustM4.Lookup.member_step
#print axioms RustM4.Lookup.navigate
#print axioms RustM4.Lookup.target
#print axioms RustM4.Lookup.add_key
#print axioms RustM4.Lookup.gather
#print axioms RustM4.Lookup.frozen
#print axioms RustM4.Lookup.providers
#print axioms RustM4.signature_reads
#print axioms RustM4.Roles.row_role
#print axioms RustM4.Roles.decide_guard
#print axioms RustM4.Roles.missing
#print axioms RustM4.Roles.mark
#print axioms RustM4.Roles.visit
#print axioms RustM4.Roles.walk
#print axioms RustM4.Roles.fill
#print axioms RustM4.Roles.closed_reader
#print axioms RustM4.Roles.close_run
#print axioms RustM4.Roles.answers
#print axioms RustM4.Support.scan
#print axioms RustM4.Support.assign
#print axioms RustM4.Support.certified
#print axioms RustM4.Support.grounded_reference
#print axioms RustM4.Support.enumerate_loop
#print axioms RustM4.Support.solve
#print axioms RustM4.grounded_selection
#print axioms RustM4.Support.domain_of
#print axioms RustM4.Support.key_order
#print axioms RustM4.Support.wait_for_guards
#print axioms RustM4.Support.has_internal
#print axioms RustM4.Support.informed
#print axioms RustM4.Support.classify_loop
#print axioms RustM4.Support.select_domain
#print axioms RustM4.link_domain
#print axioms RustM4.complete_guards
#print axioms RustM4.Structural.child
#print axioms RustM4.Structural.member_edges
#print axioms RustM4.Structural.clause_edges
#print axioms RustM4.structural_children
#print axioms RustM4.structural_budget
#print axioms RustM4.Structural.check_iff
#print axioms RustM4.Structural.source
#print axioms RustM4.Structural.host_refusal
#print axioms RustM4.Structural.FirstRefusal.unique
#print axioms RustM4.registered_levels
#print axioms RustM4.parent_order
#print axioms RustM4.ParentGraph.incoming_prefix
#print axioms RustM4.ParentGraph.public_prefix
#print axioms RustM4.ParentGraph.Tour.exact
#print axioms RustM4.ParentGraph.Tour.unique
#print axioms RustM4.Host.Registration.access
#print axioms RustM4.host_bounds
#print axioms RustM4.Host.packed_submission
#print axioms RustM4.host_preflight
#print axioms RustM4.host_verdict
#print axioms RustM4.submission_verdict
#print axioms RustM4.Host.progress
#print axioms RustM4.HostRules.measured_stage
#print axioms RustM4.Host.Input.Record.key_space
#print axioms RustM4.Host.BooleanPair.refused
#print axioms RustM4.Host.BooleanPair.unused_conflict
#print axioms RustM4.Roles.Example.across_operations
#print axioms RustM4.HostRules.ContextPair.contexts
#print axioms RustM4.HostRules.ContextPair.accepts
#print axioms RustM4.HostRules.ContextPair.refuses
#print axioms RustM4.Host.Input.boolean_input
#print axioms RustM4.Host.Example.shared
#print axioms RustM4.HostTree.image_grows
#print axioms RustM4.HostTree.program_one
#print axioms RustM4.HostTree.validated_follows
#print axioms RustM4.HostTree.structural_agreement
#print axioms RustM4.HostTree.declared_follows
#print axioms RustM4.HostTree.repeats_follow
#print axioms RustM4.HostTree.submitted_tokens
#print axioms RustM4.HostRules.stage
#print axioms RustM4.HostRules.validated_same
#print axioms RustM4.HostRules.plain_space
#print axioms RustM4.HostRules.Counted.exists_size
#print axioms RustM4.HostRules.Counted.travel
#print axioms RustM4.Admit.Walk.survey
#print axioms RustM4.HostRules.first
#print axioms RustM4.HostRules.Regions.alias_names
#print axioms RustM4.HostRules.lexical_terminal
#print axioms RustM4.HostRules.Regions.external_heads
#print axioms RustM4.HostRules.Regions.screen_flags
#print axioms RustM4.HostRules.Regions.Cut.only
#print axioms RustM4.HostRules.first_from_graph
#print axioms RustM4.HostRules.Lookup.hit_iff
#print axioms RustM4.HostRules.Lookup.diamond
#print axioms RustM4.HostRules.Calm.diamond
#print axioms RustM4.HostRules.Lookup.separate
#print axioms RustM4.HostRules.ContextPair.separate_owners
#print axioms RustM4.HostRules.AfterStructure.source
#print axioms RustM4.HostRules.AfterStructure.admitted
#print axioms RustM4.HostRules.Exhausted.limits
#print axioms RustM4.HostRules.Judges.no_limit
#print axioms RustM4.HostRules.Plain.initial
#print axioms RustM4.HostRules.plain_charges
#print axioms RustM4.HostRules.plain_iff
#print axioms RustM4.Host.Example.shared_bill
#print axioms RustM4.Host.Example.payment_order
#print axioms RustM4.Host.checked_levels
#print axioms RustM4.Host.Storage.stored
#print axioms RustM4.Host.Storage.from_builder
#print axioms RustM4.intrinsic_miss
#print axioms RustM4.Lookup.canonical_miss
#print axioms RustM4.Lookup.failed_path
#print axioms RustM4.Lookup.exposure_step
#print axioms RustM4.Lookup.pending_step
#print axioms RustM4.Lookup.permitted
#print axioms RustM4.Lookup.use_name
#print axioms RustM4.Roles.callback
#print axioms RustM4.Host.public_provenance
#print axioms RustM4.Host.submit_iff
#print axioms RustM4.Admit.together
#print axioms RustM4.Host.verify_consistent
#print axioms RustM4.admission_errors
#print axioms RustM4.sourced
#print axioms RustM4.unique_clause_view
#print axioms RustM4.source_guards
#print axioms RustM4.incoming_tokens
#print axioms RustM4.zero_supply
#print axioms RustM4.host_literal
#print axioms RustM4.literal_records
#print axioms RustM4.admitted_execution
#print axioms RustM4.Host.public_mapping
#print axioms RustM4.Ownership.resolved
#print axioms RustM4.Rows.Decodes.changed
#print axioms RustM4.Rows.RowTable.distinct
#print axioms RustM4.CoreView.view_one
#print axioms RustM4.CoreView.Wrapper.detached
#print axioms RustM4.CoreView.Wrapper.parenthesized
#print axioms RustM4.CoreView.Wrapper.reused
#print axioms RustM4.Access.Judgment.Witness.sibling_positions
#print axioms RustM4.Access.Judgment.Witness.branch_positions
#print axioms RustM4.Rows.computed
#print axioms RustM4.Access.Root.row_positions
#print axioms RustM4.Access.network_rows
#print axioms RustM4.Access.reached_rows
#print axioms RustM4.Patterns.read_next
#print axioms RustM4.Rows.signature_read
#print axioms RustM4.Rows.minimum_row
#print axioms RustM4.Rows.saved
#print axioms RustM4.CallerTables.room
#print axioms RustM4.CallerTables.impossible
#print axioms RustM4.Clauses.requests
#print axioms RustM4.Clauses.plain
#print axioms RustM4.Clauses.refused_host
#print axioms RustM4.Clauses.paired
#print axioms RustM4.Clauses.invalid
#print axioms RustM4.Clauses.unchanged
#print axioms RustM4.Route.resolution_frame
#print axioms RustM4.Rows.gate
#print axioms RustM4.Rows.Example.original
#print axioms RustM4.Rows.Example.wrong_rows
#print axioms RustM4.Rows.Example.moved_gate
#print axioms RustM4.Ownership.root_enlisted
#print axioms RustM4.Access.Root.traverse
#print axioms RustM4.Host.AliasPair.constructed
#print axioms RustM4.Host.AliasPair.contexts
#print axioms RustM4.Host.AliasPair.submitted_verdict
#print axioms RustM4.Access.Root.tour
#print axioms RustM4.Access.Root.collected
#print axioms RustM4.Access.published_gate
#print axioms RustM4.Ownership.root_build
#print axioms RustM4.Access.root_entry
#print axioms RustM4.Access.gate_from_passes
#print axioms RustM4.Lowering.PreludeSlots.addresses
#print axioms RustM4.Patterns.Column.fits
#print axioms RustM4.Rows.fits
#print axioms RustM4.Rows.saved_head
#print axioms RustM4.Access.source_entry
#print axioms RustM4.Access.source_gate
#print axioms RustM4.Rows.saved_gate
#print axioms RustM4.Access.source_before
#print axioms RustM4.Access.run_before
#print axioms RustM4.Access.source_ready
#print axioms RustM4.Access.capture_index
#print axioms RustM4.Access.run_large
#print axioms RustM4.Access.run_required
#print axioms RustM4.Access.native_head
#print axioms RustM4.Access.run_cutoff
#print axioms RustM4.Access.beyond
#print axioms RustM4.Sheet.Word.equal
#print axioms RustM4.Sheet.published
#print axioms RustM4.Sheet.binding
#print axioms RustM4.Sheet.run_fragment
#print axioms RustM4.Sheet.run_diagnosed
#print axioms RustM4.Sheet.Frame.present
#print axioms RustM4.Sheet.source_worksheet
#print axioms RustM4.Access.source_rows
#print axioms RustM4.Access.published_rows
#print axioms RustM4.Access.admission_gate
#print axioms RustM4.Rows.supply
#print axioms RustM4.Rows.Decodes.demand
#print axioms RustM4.Access.GateReport.observation
#print axioms RustM4.Lowering.SlotCount.appended
#print axioms RustM4.HostRules.paid_iff
#print axioms RustM4.HostRules.covered
#print axioms RustM4.Host.Input.data_submission
#print axioms RustM4.HostRules.DataRoot.distinct
#print axioms RustM4.HostAnswer.data
#print axioms RustM4.Host.Input.reachable_submission
#print axioms RustM4.Access.layout_created
#print axioms RustM4.Access.Forest.ranked
#print axioms RustM4.Rows.previous
#print axioms RustM4.Route.refused_root
#print axioms RustM4.SourceAdmission.check_root
#print axioms RustM4.SourceAdmission.published
#print axioms RustM4.Loading.unselected
#print axioms RustM4.Loading.enabled_queue
#print axioms RustM4.Loading.acquired_queue
#print axioms RustM4.Loading.deferred_sites
#print axioms RustM4.Loading.Families.only
#print axioms RustM4.Loading.eager_output
#print axioms RustM4.FixedMiss.question
#print axioms RustM4.FixedMiss.own_input
#print axioms RustM4.FixedMiss.own_calculation
#print axioms RustM4.FixedMiss.calculation_receiver
#print axioms RustM4.FixedMiss.other_head
#print axioms RustM4.FixedMiss.Opens.run
#print axioms RustM4.FixedMiss.candidates
#print axioms RustM4.FixedMiss.lookup
#print axioms RustM4.FixedMiss.fixed_lists
#print axioms RustM4.FixedMiss.Receiver.miss
#print axioms RustM4.FixedMiss.Receiver.retains
#print axioms RustM4.FixedMiss.can_promote
#print axioms RustM4.FixedMiss.Candidates.raw
#print axioms RustM4.FixedMiss.Asked.raw
#print axioms RustM4.FixedMiss.keeps_member
#print axioms RustM4.FixedMiss.Candidates.run
#print axioms RustM4.FixedMiss.immediate
#print axioms RustM4.FixedMiss.residual
#print axioms RustM4.FixedMiss.all_roots
#print axioms RustM4.FixedMiss.ambiguity
#print axioms RustM4.Propagation.closure
#print axioms RustM4.Propagation.settle
#print axioms RustM4.Propagation.ambiguity
#print axioms RustM4.Propagation.Example.both
#print axioms RustM4.GraceReason.opened
#print axioms RustM4.GraceReason.enclosing
#print axioms RustM4.GraceReason.fixed
#print axioms RustM4.GraceReason.supply
#print axioms RustM4.GraceReason.decision
#print axioms RustM4.SourceImage.splice
#print axioms RustM4.Lowering.target
#print axioms RustM4.Lowering.assignment
#print axioms RustM4.Support.choose_position
#print axioms RustM4.Loading.pending_offer
#print axioms RustM4.Loading.request
#print axioms RustM4.Reporting.record
#print axioms RustM4.Reporting.display
#print axioms RustM3.integrated_observation

#print axioms RustM2.supply_binding
#print axioms RustM2.invalid_layout
#print axioms RustM2.coordinates
#print axioms RustM2.source_positions
example : RustM3.ByteMap := RustM3.byte_map
#print axioms RustM3.byte_map
#print axioms RustM3.byte_boundary
#print axioms RustM3.interior
#print axioms RustM3.half_open
#print axioms RustM3.adjacency
#print axioms RustM3.Lex.tokenize
#print axioms RustM3.Lex.unique
#print axioms RustM3.Decimal.conversion
#print axioms RustM3.Decimal.equality
#print axioms RustM3.Layout.prepared
#print axioms RustM3.Names.intern
#print axioms RustM3.Recovery.expect
#print axioms RustM3.Recovery.finish
#print axioms RustM3.no_execution
#print axioms RustM3.omitted
#print axioms RustM3.Fragment.prepared
#print axioms RustM3.Fragment.readApplication
#print axioms RustM3.Fragment.admittedCall
#print axioms RustM3.Fragment.preservation
#print axioms RustM3.Fragment.retired_dichotomy
#print axioms RustM3.Fragment.overSourceLimit
#print axioms RustM3.Projection.exact_view
#print axioms RustM3.Projection.sound
#print axioms RustM3.Projection.classification
#print axioms RustM3.source_limit
#print axioms RustM3.accepts_iff
#print axioms RustM3.rejection
#print axioms RustM3.source_parser
#print axioms RustM3.source_complete
#print axioms RustM3.source_acceptance
#print axioms RustM3.source_rejection
#print axioms RustM3.source_refusal
#print axioms RustM3.source_execution
#print axioms RustM3.Grammar.sameOut
#print axioms RustM3.Clauses.authority
#print axioms RustM3.Clauses.production
#print axioms RustM3.Clauses.fromSource
#print axioms RustM3.Location.aligned
#print axioms RustM3.Location.lexical
#print axioms RustM3.Location.source_positions
#print axioms RustM3.Location.exact_location
#print axioms RustM3.Location.at_eof
#print axioms RustM3.Location.partitioned
#print axioms RustM3.Provenance.report_positions
#print axioms RustM3.Depth.preflight
#print axioms RustM3.Driver.capturedCount
#print axioms RustM3.Driver.metaThenDuplicate
#print axioms RustM3.Witness.acceptedList
#print axioms RustM3.Witness.multipliedFirst
#print axioms RustM3.Witness.closerAndRefusal
#print axioms RustM3.Witness.starPair
#print axioms RustM3.Witness.carriagePair
#print axioms RustM3.Witness.explicitZero
#print axioms RustM3.Witness.oneEmptyPattern
#print axioms RustM3.Witness.emptyStringPattern
#print axioms RustM3.Witness.commentedExecution
#print axioms RustM3.Witness.pendingExecution
#print axioms RustM3.run_coverage
#print axioms RustM3.Host.reports
#print axioms RustM3.Host.terminal
#print axioms RustM3.Origin.origins
#print axioms RustM3.Origin.recovered
#print axioms RustM3.Projection.project_total
#print axioms RustM3.Safety.paidRoot
#print axioms RustM3.Safety.enterTotal
#print axioms RustM3.Safety.executionTotal
#print axioms RustM2.Front.front
#print axioms RustM2.Front.refused
#print axioms RustM2.execution
#print axioms RustM2.source_observation
#print axioms RustM2.integrated
#print axioms RustM2.limit_outside
#print axioms RustM2.malformed_source
#print axioms RustM2.admitted_source
#print axioms RustM2.literal_source
#print axioms RustM2.Application.minimum
#print axioms RustM2.Application.once
#print axioms RustM2.Application.early_rejection
#print axioms RustM2.Application.successful
#print axioms RustM2.Application.ordinary_rejection
#print axioms RustM2.Application.failed_spread
#print axioms RustM2.Application.failed_demand
#print axioms RustM2.Locations.reported
#print axioms RustM2.Encoding.overlength
#print axioms RustM2.Encoding.worksheet
#print axioms RustM2.Encoding.spelling_roundtrip
#print axioms RustM2.Encoding.beyond_source
#print axioms RustM2.Encoding.limit_outside

/-! Use the same transitive dependency computation as #print axioms on
every imported declaration in the three local libraries, private proofs
included. Report each named public claim with its source line for the
independent discovery check in Verify.ps1. -/

open Lean in
run_cmd do
  let env ← getEnv
  -- Keep the two incoming-token outcomes even if both the source and
  -- compiled inventories shrink in tandem.
  for claim in [`RustM4.Host.Witness.unmarked,`RustM4.Host.Witness.lost] do
    unless (env.find? claim).any (·.isTheorem) do
      throwError "Missing nonvacuity witness {claim}"
  let mut count : Nat := 0
  let mut audited : Nat := 0
  let mut obligations : Array Name := #[]
  let mut witnesses : NameMap Name := {}
  let mut specifications : Array Name := #[]
  let mut independent : Array Name := #[]
  let mut production : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Proofs,`Relations,`Generated].any (·.isPrefixOf mod) do continue
    for ci in data.constants do
      let n := ci.name
      let axs ← collectAxioms n
      audited := audited + 1
      for ax in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "Unreviewed axiom {ax} in {n}"
      -- Follow both the actual entry points and the declarative vocabulary,
      -- including relations that are parameterized by a grammar or a tree.
      if isPrivateName n || n.isInternal then continue
      if (`Relations).isPrefixOf mod then specifications := specifications.push n
      -- Audit parameterized definitions in every specification module.
      -- Compiler eliminators are reached from their users. Constructor
      -- premises are reached from the owning inductive.
      if (`Relations.M4).isPrefixOf mod then
        unless env.isProjectionFn n || isAuxRecursor env n || (ci matches .recInfo _) do
          independent := independent.push n
      if (`Generated).isPrefixOf mod && (`katlang_kernel).isPrefixOf n then
        if let .defnInfo _ := ci then production := production.push n
      if ci.type == .sort .zero && (`Relations).isPrefixOf mod then
        obligations := obligations.push n
      if !ci.isTheorem || env.isProjectionFn n then continue
      let some loc ← findDeclarationRanges? n | continue
      if let .const goal _ := ci.type then
        if (`Proofs).isPrefixOf mod then witnesses := witnesses.insert goal n
      if n == ``RustM3.Fragment.retired_dichotomy then
        unless ci.type.isAppOf ``Not && ci.type.appArg!.isConstOf ``RustM2.ExactDomain do
          throwError "Changed counterexample conclusion"
        witnesses := witnesses.insert ``RustM2.ExactDomain n
      count := count + 1
      let names := String.intercalate "," (axs.toList.map Name.toString)
      logInfo m!"Claim {mod} {n} at {loc.selectionRange.pos.line} axioms [{names}]"
  -- Explicit end-to-end goals are visible even during development.
  -- Missing ordinary proof obligations still stop the library build.
  let required : List Name := [
    ``RustM4.Completion.ProductionCoverage,
    ``RustM4.Completion.FragmentAgreement,
    ``RustM4.Completion.SourceProgress,
    ``RustM4.Completion.ParserStorage,
    ``RustM4.Completion.SourceLookup,
    ``RustM4.Completion.SignatureConstruction,
    ``RustM4.Completion.AccessConstruction,
    ``RustM4.Completion.ReportHistory,
    ``RustM4.Completion.SourceVerdict,
    ``RustM4.Completion.HostDecisionBound,
    ``RustM4.HostTree.StructuralAgreement]
  for goal in required do
    unless obligations.contains goal do throwError "Missing completion goal {goal}"
  for goal in obligations do
    if required.contains goal && (witnesses.find? goal).isNone then
      logInfo m!"Open M4 obligation {goal}"
      continue
    let some witness := witnesses.find? goal | throwError "No public theorem for {goal}"
    if goal == ``RustM2.ExactDomain then
      logInfo m!"Historical proposition {goal} refuted by {witness}"
    else
      logInfo m!"Observation {goal} proved by {witness}"
  logInfo m!"Public claims {count}, declarations audited {audited}"

  -- These judgements describe inputs and observations. Every local
  -- dependency must be a relation or data. In particular also inspect
  -- constructor premises of inductive judgements, which are absent from
  -- the type of the inductive declaration itself. ProofInventory checks
  -- the resulting names against the pinned file of generated definitions.
  if independent.isEmpty || production.isEmpty then throwError "Missing M4 audit roots"
  logInfo m!"M4 independent roots {independent.size}, generated roots {production.size}"
  let mut inspect := independent ++ #[
    ``RustM2.Input, ``RustM3.BoundaryAt, ``RustM3.Lex.Document, ``RustM3.Spec,
    ``RustM3.Grammar.language, ``RustM3.Grammar.syntaxRules, ``RustM3.Accepts,
    ``RustM3.Storage.Corresponds, ``RustM3.Storage.History, ``RustM3.Projection.View,
    ``RustM3.Host.Decision, ``RustM3.Clauses.Branch, ``RustM3.Decimal.literal]
  -- Exceptions are measured *heads* on the left of equality at a named
  -- contract. Both the arguments and the full expected side remain under
  -- inspection. An auxiliary function in the same file has no exception.
  let measured : List (Name × List Name) := [
    (`RustM4.Completion.ProductionCoverage, [`katlang_kernel.parser.parse, `katlang_kernel.run]),
    (`RustM4.Completion.FragmentAgreement, [`katlang_kernel.run]),
    (`RustM4.Completion.SourceProgress, [`katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.Completion.ParserStorage, [`katlang_kernel.parser.parse, `katlang_kernel.graph.Graph.empty]),
    (`RustM4.SourceImage.Acquired, [`katlang_kernel.graph.Graph.empty, `katlang_kernel.lower.append, `katlang_kernel.prelude.install, `katlang_kernel.graph.Graph.slot]),
    (`RustM4.SourceImage.Parsed, [`katlang_kernel.parser.parse]),
    (`RustM4.SourceImage.Appended, [`katlang_kernel.lower.append, `katlang_kernel.lower.root]),
    (`RustM4.Completion.SourceLookup, [`katlang_kernel.run, `katlang_kernel.parser.parse, `katlang_kernel.acquire, `katlang_kernel.with_modules, `katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.Completion.SignatureConstruction, [`katlang_kernel.run, `katlang_kernel.parser.parse, `katlang_kernel.acquire, `katlang_kernel.begin, `katlang_kernel.resolve, `katlang_kernel.with_modules]),
    (`RustM4.Completion.Settled, [`katlang_kernel.«structure».queries.Facts.dot, `katlang_kernel.«structure».queries.Facts.resolve, `katlang_kernel.«structure».solve.Changes.new]),
    (`RustM4.Completion.SelectedBody, [`katlang_kernel.materialization.select_clause, `katlang_kernel.admission.joining.submit, `katlang_kernel.admission.joining.Submitted.join, `katlang_kernel.materialization.select_for]),
    (`RustM4.Completion.SavedRows, [`katlang_kernel.with_modules, `katlang_kernel.exposure.rows.Exposure.gate]),
    (`RustM4.Completion.AccessConstruction, [`katlang_kernel.run, `katlang_kernel.exposure.rows.Exposure.gate, `katlang_kernel.with_modules]),
    (`RustM4.Completion.ReportHistory, [`katlang_kernel.analyze, `katlang_kernel.with_modules, `katlang_kernel.materialization.select_clause]),
    (`RustM4.Completion.SourceVerdict, [`katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.Completion.HostDecisionBound, [`katlang_kernel.host.submit]),
    (`RustM4.IntrinsicMiss, [`katlang_kernel.«structure».queries.Facts.miss_route, `katlang_kernel.exposure.collect.reads_fallback]),
    (`RustM4.SourceGuards, [`katlang_kernel.parser.parse, `katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.AdmissionErrors, [`katlang_kernel.admission.translate]),
    (`RustM4.RegisteredLevels, [`katlang_kernel.host.submit_loop]),
    (`RustM4.ParentOrder, [`katlang_kernel.admission.order.parents, `katlang_kernel.admission.provenance.incoming]),
    (`RustM4.ValidatedSubmission, [`katlang_kernel.host.submit]),
    (`RustM4.ComparedSubmission, [`katlang_kernel.host.submit]),
    (`RustM4.HostRoute, [`katlang_kernel.host.submit, `katlang_kernel.admission.provenance.verify, `katlang_kernel.admission.order.declarations]),
    (`RustM4.HostAnswer.mk, [`katlang_kernel.host.submit]),
    (`RustM4.HostAnswer.verdict, [`katlang_kernel.host.submit]),
    (`RustM4.HostResult, [`katlang_kernel.host.submit]),
    (`RustM4.Host.Input.Calls.start, [`katlang_kernel.host.submission]),
    (`RustM4.Host.Input.Call.word, [`katlang_kernel.host.Submission.name]),
    (`RustM4.Host.Input.Call.expression, [`katlang_kernel.host.Submission.expression]),
    (`RustM4.Host.Input.Call.rows, [`katlang_kernel.host.Submission.rows]),
    (`RustM4.Host.Input.Call.patterns, [`katlang_kernel.host.Submission.patterns]),
    (`RustM4.Host.Input.Call.level, [`katlang_kernel.host.Submission.level]),
    (`RustM4.Host.Input.Call.named, [`katlang_kernel.host.Submission.level_with_parameters]),
    (`RustM4.Host.Input.Call.builtin, [`katlang_kernel.host.Submission.builtin]),
    (`RustM4.Host.Input.Call.algorithm, [`katlang_kernel.host.Submission.algorithm]),
    (`RustM4.HostBounds, [`katlang_kernel.host.bounds.valid]),
    (`RustM4.IncomingTokens, [`katlang_kernel.admission.provenance.incoming]),
    (`RustM4.ZeroSupply, [`katlang_kernel.signature.shapes.requires]),
    (`RustM4.HostLiteral, [`katlang_kernel.host.literal]),
    (`RustM4.LiteralRecords, [`katlang_kernel.lower.number]),
    (`RustM4.AdmittedExecution, [`katlang_kernel.run, `katlang_kernel.exposure.rows.Exposure.gate, `katlang_kernel.elaboration.elaborate, `katlang_kernel.evaluation.execute]),
    (`RustM4.SourcedGroups, [`katlang_kernel.parser.parse, `katlang_kernel.graph.Graph.empty, `katlang_kernel.lower.append, `katlang_kernel.lower.root, `katlang_kernel.with_modules, `katlang_kernel.prelude.install, `katlang_kernel.acquire, `katlang_kernel.complete]),
    (`RustM4.StoredRepresentations, [`katlang_kernel.admission.written.Shapes.new, `katlang_kernel.admission.written.Shapes.visit, `katlang_kernel.admission.written.Shapes.node]),
    (`RustM4.SelectionRule, [`katlang_kernel.signature.search.Rule.failure]),
    (`RustM4.LiftingPlans, [`katlang_kernel.signature.seal.Selection.seal]),
    (`RustM4.PhysicalOwners, [`katlang_kernel.exposure.levels.Levels.new, `katlang_kernel.exposure.levels.Levels.depth]),
    (`RustM4.OuterLookup, [`katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.EagerLookup, [`katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.SignatureReads, [`katlang_kernel.scope.build, `katlang_kernel.signature.equations.Selection.references]),
    (`RustM4.ProviderOrder, [`katlang_kernel.scope.build, `katlang_kernel.«structure».Facts.empty, `katlang_kernel.«structure».Facts.extend, `katlang_kernel.«structure».opens.Facts.providers]),
    (`RustM4.GroundedSelection, [`katlang_kernel.signature.rounds.Reading.classify, `katlang_kernel.signature.search.Domain.solve]),
    (`RustM4.LinkDomain, [`katlang_kernel.signature.components.Domain.of]),
    (`RustM4.StructuralBudget, [`katlang_kernel.preflight.check]),
    (`RustM4.StructuralChildren, [`katlang_kernel.preflight.edges.child]),
    (`RustM4.RowOwnership, [`katlang_kernel.scope.Level.rows]),
    (`RustM4.ExposureSetup, [`katlang_kernel.exposure.Flow.new]),
    (`RustM4.AccessReports, [`katlang_kernel.reports.Reports.denials]),
    (`RustM4.Host.Built.start, [`katlang_kernel.host.submission]),
    (`RustM4.Host.Built.name, [`katlang_kernel.host.Submission.name]),
    (`RustM4.Host.Built.expr, [`katlang_kernel.host.Submission.expression]),
    (`RustM4.Host.Built.rows, [`katlang_kernel.host.Submission.rows]),
    (`RustM4.Host.Built.patterns, [`katlang_kernel.host.Submission.patterns]),
    (`RustM4.Host.Built.level, [`katlang_kernel.host.Submission.level]),
    (`RustM4.Host.Built.named, [`katlang_kernel.host.Submission.level_with_parameters]),
    (`RustM4.Host.Built.builtin, [`katlang_kernel.host.Submission.builtin]),
    (`RustM4.Host.Built.algorithm, [`katlang_kernel.host.Submission.algorithm]),
    -- ProductionCoverage reaches this M3 constructor through Case. Measure
    -- its execution call just as in Projected.ran. The program, report,
    -- View, Ran and Live remain inside the independence traversal.
    (`RustM3.Projection.Case.execution, [`katlang_kernel.evaluation.execute]),
    (`RustM2.FragmentPlan.outside, [`katlang_kernel.syntax.project]),
    (`RustM2.FragmentPlan.literal, [`katlang_kernel.syntax.project]),
    (`RustM2.FragmentPlan.call, [`katlang_kernel.syntax.project, `katlang_kernel.elaboration.application]),
    (`RustM2.Projected.diagnosed, [`katlang_kernel.parser.parse, `katlang_kernel.elaboration.refusal]),
    (`RustM2.Projected.large, [`katlang_kernel.parser.parse]),
    (`RustM2.Projected.outside, [`katlang_kernel.parser.parse]),
    (`RustM2.Projected.ran, [`katlang_kernel.parser.parse, `katlang_kernel.evaluation.execute])]
  let dependencies (key : Name) (body : Expr) : Lean.Elab.Command.CommandElabM (Array Name) := do
    -- Lean repeats a recursive constructor's premises in its generated
    -- below constructor. Inspect both, with exactly the same measured
    -- head on the left. Never grant the exception to a helper definition.
    let contract := match key, env.find? key with
      | .str (.str family "below") label, some (.ctorInfo _) =>
        if family == `RustM4.Host.Built || family == `RustM4.Host.Input.Calls then
          Name.str family label
        else key
      | _, _ => key
    let some (_,heads) := measured.find? (fun p => p.1 == contract) | return body.getUsedConstants
    let mut remaining := #[body]
    let mut found : Array Name := #[]
    while !remaining.isEmpty do
      let sub := remaining.back!
      remaining := remaining.pop
      if sub.isAppOfArity ``Eq 3 then
        let actual := sub.appFn!.appArg!
        if let some op := actual.getAppFn.constName? then
          if heads.contains op then
            let expected := sub.appArg!
            remaining := remaining.push sub.appFn!.appFn!.appArg! ++ actual.getAppArgs
            -- The post-identification continuation is also a measured
            -- call. Its arguments and the wrapper are still inspected.
            if key == `RustM4.HostRoute && op == `katlang_kernel.host.submit &&
                expected.isAppOf ``Aeneas.Std.bind &&
                expected.appFn!.appArg!.isAppOf ``katlang_kernel.admission.identified then
              remaining := remaining.push expected.appFn!.appFn! ++
                expected.appFn!.appArg!.getAppArgs
              remaining := remaining.push expected.appArg!
            else
              remaining := remaining.push expected
            logInfo m!"Measured dependency {key} {op}"
            continue
      match sub with
      | .const n _ => found := found.push n
      | .app f x => remaining := (remaining.push f).push x
      | .lam _ t b _ | .forallE _ t b _ => remaining := (remaining.push t).push b
      | .letE _ t v b _ => remaining := ((remaining.push t).push v).push b
      | .mdata _ e | .proj _ _ e => remaining := remaining.push e
      | _ => pure ()
    return found
  let mut localSeen : NameSet := {}
  let mut generation : Nat := 0
  while !inspect.isEmpty do
    let key := inspect.back!
    inspect := inspect.pop
    if localSeen.contains key then continue
    localSeen := localSeen.insert key
    let some idx := env.getModuleIdxFor? key | continue
    let origin := env.header.moduleNames[idx.toNat]!
    if (`Proofs).isPrefixOf origin then throwError "Specification depends on proof module at {key}"
    let model := (`Generated).isPrefixOf origin
    unless model || (`Relations).isPrefixOf origin do continue
    let some info := env.find? key | throwError "Missing specification dependency {key}"
    if model && (info matches .defnInfo _) then
      generation := generation + 1
      logInfo m!"Specification data dependency {key}"
    inspect := inspect ++ (← dependencies key info.type)
    match info with
    | .defnInfo d => inspect := inspect ++ (← dependencies key d.value)
    | .opaqueInfo d => inspect := inspect ++ (← dependencies key d.value)
    | .inductInfo d => inspect := inspect ++ d.ctors.toArray
    | _ => pure ()
  logInfo m!"Specification model definitions {generation}"

  -- Walk computational definitions, types and opaque values separately.
  -- Include every obligation, the generated code and the live admission
  -- and evaluator. This is conservative. For example, the dictionary for
  -- get? also carries the panic-message path of get!. Check the compiler
  -- replacements separately. The proofs do not use native evaluation.
  let mut work := obligations ++ specifications ++ production ++ #[
    ``katlang_kernel.with_modules, ``katlang_kernel.materialization.select_clause,
    ``katlang_kernel.materialization.select_for, ``katlang_kernel.admission.joining.submit,
    ``katlang_kernel.host.submission, ``katlang_kernel.host.submit, ``katlang_kernel.host.literal,
    ``katlang_kernel.host.Submission.level_with_parameters, ``katlang_kernel.host.Submission.algorithm,
    ``katlang_kernel.host.Decision.parent_token, ``katlang_kernel.admission.check_program,
    ``katlang_kernel.lower.append, ``katlang_kernel.scope.build, ``katlang_kernel.structure.settle,
    ``katlang_kernel.signature.complete, ``katlang_kernel.rewrite.apply, ``katlang_kernel.exposure.derive,
    ``KatLang.checkIncomingProgram, ``KatLang.checkAlgorithmAdmission,
    ``KatLang.checkProgramAdmission, ``KatLang.hostTokenViolation?, ``KatLang.sameBlockWiring,
    ``KatLang.declarationDifference?, ``KatLang.selectOwnedDeclaration, ``KatLang.rootRowGate?,
    ``KatLang.missingRootInputsWith, ``KatLang.deriveExposure, ``KatLang.neverPassingReads,
    ``katlang_kernel.parser.parse, ``katlang_kernel.lexer.tokenize,
    ``katlang_kernel.source.byte_offset, ``katlang_kernel.syntax.project,
    ``RustM3.Lex.Document, ``RustM3.Spec, ``RustM3.Total, ``RustM3.Complete,
    ``RustM3.Grammar.language, ``RustM3.Clauses.Branch, ``KatLang.Algorithm.elaborateClauseGroup,
    ``RustM3.Fragment.Preservation, ``RustM3.Fragment.Image, ``RustM3.Fragment.ParsedRoot,
    ``katlang_kernel.run, ``katlang_kernel.source.position,
    ``katlang_kernel.evaluation.enter, ``katlang_kernel.elaboration.elaborate,
    ``RustM2.Input, ``RustM2.Locations.Safe,
    ``RustM2.Encoding.read, ``RustM2.Encoding.Source, ``RustM2.Trace, ``RustM2.Live,
    ``KatLang.withAdmittedProgram, ``KatLang.runResultM, ``RustM2.countedRoot,
    ``katlang_kernel.binder.Layout.new, ``katlang_kernel.binder.Layout.minimum,
    ``katlang_kernel.binder.Layout.accepts, ``katlang_kernel.binder.Layout.allocate,
    ``katlang_kernel.binder.plan_level, ``katlang_kernel.binder.Plan.source,
    ``RustBinder.classify, ``RustBinder.signatureKind, ``RustBinder.interpret,
    ``RustBinder.observe, ``RustBinder.withSources,
    ``KatLang.NeedPattern.ofParameter, ``KatLang.needClauseHead,
    ``KatLang.CallableSignature.acceptsItemCount, ``KatLang.needCardinalityGate,
    ``KatLang.needLevelSources, ``RustBinder.Located, ``RustBinder.Ordered,
    ``RustBinder.Decides, ``RustBinder.Validation, ``KatLang.ParameterPattern.minimumSuppliedSlots]
  let reviewed := [`Nat.add, `Nat.sub, `Nat.pred, `Nat.decLt, `Nat.decLe, `Nat.ble, `Nat.decEq,
    `Nat.beq, `Nat.div, `Nat.mod, `Nat.modCore, `Nat.pow, `Nat.mul, `Nat.shiftRight, `Nat.land,
    `UInt32.ofBitVec, `UInt32.toNat, `UInt32.toBitVec, `Char.ofNatAux, `String.ofList,
    `UInt8.ofNat, `UInt8.ofBitVec, `ByteArray.emptyWithCapacity, `Array.emptyWithCapacity,
    `Array.mk, `ByteArray.mk, `ByteArray.push, `Array.push, `Array.toList, `String.ofByteArray,
    `String.Internal.append, `panicCore, `System.Platform.getNumBits,
    `Int.negSucc, `Int.ofNat, `Int.decLt, `Int.add, `Int.sub, `Int.neg, `Int.decNonneg,
    `Int.decLe, `Int.decEq, `Int.mul, `Int.tmod, `Int.tdiv, `Int.emod, `Int.natAbs,
    `Nat.shiftLeft, `Nat.lor, `Array.set, `Array.get!Internal, `Array.getInternal, `Array.size,
    `ByteArray.size, `ByteArray.get, `ByteArray.compare, `ByteArray.data, `ByteArray.decidableLT,
    `String.append, `String.push, `String.compare, `String.decidableLT, `String.decEq,
    `String.toByteArray, `String.utf8ByteSize, `String.Internal.length, `String.Internal.foldl,
    `String.Internal.isEmpty, `String.Internal.pushn, `UInt8.decEq, `UInt8.toBitVec, `UInt8.decLt,
    `UInt8.toNat, `UInt8.toUInt32, `UInt8.land, `UInt32.decEq, `UInt32.decLe, `UInt32.decLt,
    `UInt32.ofNatLT, `UInt32.ofNat, `UInt32.shiftLeft, `UInt32.mod, `UInt32.lor,
    -- The canonical exposure keys compare a name's first byte. Both have an ordinary
    -- Lean body, which is what every proof reads.
    `String.getUTF8Byte, `String.Slice.Pattern.Internal.memcmpStr]
  -- Pinned Aeneas uses irreducible_def for the width and bound of each used scalar.
  -- Follow their equality wrappers, including the opaque values themselves.
  let mut wrappers : NameSet := {}
  for key in [``Aeneas.Std.UScalar.max, ``Aeneas.Std.Usize.max, ``Aeneas.Std.Usize.numBits,
              ``Aeneas.Std.U8.max, ``Aeneas.Std.U8.numBits,
              ``Aeneas.Std.U16.max, ``Aeneas.Std.U16.numBits,
              ``Aeneas.Std.U32.max, ``Aeneas.Std.U32.numBits,
              ``Aeneas.Std.U128.max, ``Aeneas.Std.U128.numBits] do
    let some (.defnInfo d) := env.find? key | throwError "Missing scalar constant {key}"
    for dep in d.value.getUsedConstants do
      if dep.eraseMacroScopes == `Aeneas.Std.wrapped then
        wrappers := wrappers.insert dep
        logInfo m!"Reviewed scalar {key} via {dep}"
  let mut seen : NameSet := {}
  let mut stepCount : Nat := 0
  while !work.isEmpty do
    let decl := work.back!
    work := work.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl | throwError "Unresolved {decl}"
    work := work ++ info.type.getUsedConstants
    if let some origin := Compiler.getImplementedBy? env decl then
      let ctor := decl.toString.endsWith ".ctorIdx" && origin == decl ++ `_impl
      unless ctor || [(`Nat.repr, `Nat.reprFast), (`Array.modifyM, `Array.modifyMUnsafe),
          (`List.attachWith, `List.attachWithImpl), (`Lean.Name.str, `Lean.Name.str._override),
          (`Lean.Name.anonymous, `Lean.Name.anonymous._override)].contains
          (decl, privateToUserName origin) do
        throwError "Unreviewed implementation of {decl} by {origin}"
    if isExtern env decl && !reviewed.contains decl then throwError "Unreviewed extern {decl}"
    if info.isUnsafe then throwError "Unsafe definition {decl}"
    match info with
    | .defnInfo d =>
      stepCount := stepCount + 1
      work := work ++ d.value.getUsedConstants
    | .opaqueInfo d =>
      work := work ++ d.value.getUsedConstants
      unless wrappers.contains decl || [`System.Platform.getNumBits, `String.Internal.append,
          `String.Internal.length, `String.Internal.foldl, `String.Internal.isEmpty,
          `String.Internal.pushn, `Std.Format.be].contains (privateToUserName decl) do
        throwError "Unreviewed opaque definition {decl}"
      logInfo m!"Reviewed opaque declaration {decl}"
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains decl do
        throwError "Unreviewed axiom {decl}"
    | _ => pure ()
  logInfo m!"Definition bodies visited {stepCount}"
