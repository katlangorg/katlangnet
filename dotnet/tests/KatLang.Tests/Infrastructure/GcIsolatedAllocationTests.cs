using System.Runtime;
using System.Runtime.CompilerServices;
using Xunit.Sdk;

namespace KatLang.Tests.Infrastructure;

/// <summary>
/// Runs this assembly's strict allocation measurements in a child test host without background GC
/// (<see cref="GcIsolatedAllocation"/>). The inventory is pinned so that a measurement cannot be
/// dropped or renamed out of the child run silently; coarse allocation bounds stay in-process.
/// </summary>
public class GcIsolatedAllocationTests
{
    [Fact]
    public void Inventory_IsPinned()
        => Assert.Equal(
            [
                "KatLang.Tests.AlgorithmParameterNamesTests.Projections_OfAParameterizedAlgorithm_CostOneSmallArray_AndTheCountIsFree_GcIsolatedChild",
                "KatLang.Tests.AlgorithmParameterNamesTests.Projections_OfAZeroParameterAlgorithm_AllocateNothing_GcIsolatedChild",
                "KatLang.Tests.AlgorithmPayloadReviewTests.WithParameters_NonUserIdentity_DoesNotAllocateDiscardedPatterns_GcIsolatedChild",
                "KatLang.Tests.CanonicalNameSetTests.WalkNames_AllocatesNothing_GcIsolatedChild",
                "KatLang.Tests.CollectionBuiltinDispatchTests.CallItems_AllocateExactlyTheirItemArray_GcIsolatedChild",
                "KatLang.Tests.CollectionBuiltinDispatchTests.ControlReadingDispatch_AllocatesNoClosureOrDelegate_GcIsolatedChild",
                "KatLang.Tests.CollectionBuiltinDispatchTests.ZeroControlDispatch_AllocatesOnlyItsCallItems_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.Atoms_OfAFlatList_AllocatesTheNumbersAndOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.CollectorMaterialization_AllocatesOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.Distinct_AllocatesItsSetOneBitSetAndOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.Distinct_LargeInput_AllocatesWithTheNumberOfFirstOccurrences_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.FusedDotReceiverItems_AllocateNothingPerItem_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.NumericReducers_AllocateNothingPerItem_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.OrderResults_AllocateThePositionsTheNumbersAndOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.OrderResults_OfDenseWholeNumbers_AllocateTheBucketsTheNumbersAndOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.RetainedTake_AllocatesOneExactArray_GcIsolatedChild",
                "KatLang.Tests.CollectionResultHandoverAllocationTests.SliceResults_AllocateOneExactArray_GcIsolatedChild",
                "KatLang.Tests.DuplicateNameAdmissionTests.AListThatRepeatsNoName_IsDecidedWithoutAllocating_GcIsolatedChild",
                "KatLang.Tests.FamilyLiteralHeadBindingTests.FlatLiteralHead_AllocatesOnlyItsEnvironment_GcIsolatedChild",
                "KatLang.Tests.FlatCaptureHeadBindingTests.BoundBodyEntry_ProjectsTheParameterNamesOncePerCall_GcIsolatedChild",
                "KatLang.Tests.FlatCaptureHeadBindingTests.FindDuplicatePropName_OfAShortPropertyList_AllocatesNothing_GcIsolatedChild",
                "KatLang.Tests.FlatCaptureHeadBindingTests.FlatCaptureHead_AllocatesExactlyItsEnvironment_AndARefusalNothing_GcIsolatedChild",
                "KatLang.Tests.LayeredNeedTierTests.ANarrowBoundaryOverAWideTier_AllocatesOneLayer_AtEveryWidth_GcIsolatedChild",
                "KatLang.Tests.LiteralClauseRunTests.ASelection_AllocatesNothing_GcIsolatedChild",
                "KatLang.Tests.LiteralClauseRunTests.ATableRead_AllocatesWhatTheOrderedRouteAllocates_AndItsIndexOnce_GcIsolatedChild",
                "KatLang.Tests.LiteralElementReleaseTests.ReleasingAnElement_AddsNoSizeToACell_AndAllocatesNothingBeyondTheDemand_GcIsolatedChild",
                "KatLang.Tests.MetaCallBindingContextTests.AnEmptyMintedNeedTier_CostsNoExtraAllocation_GcIsolatedChild",
                "KatLang.Tests.NeedCellContextAndRecordTests.ARecordsFirstPair_AllocatesNoTable_GcIsolatedChild",
                "KatLang.Tests.NeedCellDemandScaffoldingTests.AMathNativeCall_AllocatesExactlyItsReadsAndItsResult_GcIsolatedChild",
                "KatLang.Tests.NeedCellDemandScaffoldingTests.ASuspendedAsynchronousDemand_HoldsOneFrame_GcIsolatedChild",
                "KatLang.Tests.NeedCellDemandScaffoldingTests.AnUnjoinedAsynchronousDemand_AllocatesOnlyItsContextAndStateMachines_GcIsolatedChild",
                "KatLang.Tests.NeedCellDemandScaffoldingTests.AnUnjoinedSynchronousDemand_AllocatesOnlyItsContext_GcIsolatedChild",
                "KatLang.Tests.NeedCellDemandScaffoldingTests.DemandAndMathWorkloads_StayBelowTheirMeasuredBounds_GcIsolatedChild",
                "KatLang.Tests.NeedCellEdgesAndGateTests.ACellTheGraphTablesKeyed_StillLocksWithoutAllocating_GcIsolatedChild",
                "KatLang.Tests.NeedCellEdgesAndGateTests.ACell_IsItsOwnGate_AndAllocatesNothingBesideItself_GcIsolatedChild",
                "KatLang.Tests.NeedCellEdgesAndGateTests.AnUnjoinedRuntimeProjection_AllocatesNoCompletion_GcIsolatedChild",
                "KatLang.Tests.NeedCellProjectionFlightTests.IdentityOnlyProjection_RereadsAllocateNothing_GcIsolatedChild",
                "KatLang.Tests.OrdinaryCallBindingAllocationTests.BuiltinArgumentSupply_AllocatesNoIteratorOrDelegate_GcIsolatedChild",
                "KatLang.Tests.OrdinaryCallBindingAllocationTests.BuiltinCallback_AllocatesOnlyItsSupplyArrays_GcIsolatedChild",
                "KatLang.Tests.OrdinaryCallBindingAllocationTests.FlatUniqueLevel_BindingAllocatesExactlyTheResultArray_GcIsolatedChild",
                "KatLang.Tests.OrdinaryCallLookupTests.Lookups_AllocateNothing_AtAnyTier_GcIsolatedChild",
                "KatLang.Tests.ReadOnlyViewAllocationTests.TakeOwnership_AllocatesTheValueAndOneViewOverTheGivenArray_GcIsolatedChild",
                "KatLang.Tests.ScopeVisibilityRepresentationTests.Queries_AllocateIndependentlyOfTheScopeWidth_GcIsolatedChild",
                "KatLang.Tests.SemanticModelNameLookupTests.NameQueries_AllocateOnlyTheirResultLists_GcIsolatedChild",
                "KatLang.Tests.SemanticModelPositionLookupTests.PositionQueries_AllocateNothing_GcIsolatedChild",
                "KatLang.Tests.SharedValueGraphComplexityTests.HostComparer_OneComparison_OfTheDifferentlySharedPair_AllocatesUnderEightMegabytes_GcIsolatedChild",
                "KatLang.Tests.SharedValueGraphComplexityTests.ReferenceClassEntries_TheIsomorphicControlAndUnsharedTrees_StayUnderTheOneEntryBounds_GcIsolatedChild",
                "KatLang.Tests.SharedValueGraphComplexityTests.ReferenceClasses_OneComparison_OfTheDifferentlySharedPair_AllocatesUnderEightMegabytes_GcIsolatedChild",
                "KatLang.Tests.SharedValueGraphComplexityTests.ScalarFastPath_AllocatesNothing_GcIsolatedChild",
                "KatLang.Tests.WideDeconstructionScalabilityTests.TargetMetadata_DoesNotAllocateBeyondTheHelperRecord_GcIsolatedChild",
                "KatLang.Tests.WideHeadPreparationTests.WideBindingsAllocateOnlyTheirEnvironment_PreparedHeadsAndScopelessReadsNothing_GcIsolatedChild",
                "KatLang.Tests.WideParameterFrameTests.WideFrameReads_AllocateNothing_OwnAndCaptured_GcIsolatedChild",
            ],
            GcIsolatedAllocation.ChildTests(typeof(GcIsolatedAllocationTests).Assembly));

    [Fact]
    public Task StrictAllocationMeasurements_PassInAHostWithoutBackgroundGc()
        => GcIsolatedAllocation.RunChildrenAsync(typeof(GcIsolatedAllocationTests).Assembly);

    /// <summary>
    /// A failing measurement does not stop the child (on 2026-12-13 one failure hid 19 measurements): the
    /// later measurements still run and complete. Even the three-line CI summary names every failure.
    /// The full report includes each message. The planted measurements are not facts, so neither a test run nor
    /// the inventory above discovers them.
    /// </summary>
    [Fact]
    public async Task AFailingMeasurement_HidesNoLaterOne_AndTheFailureNamesEveryFailedOne()
    {
        var prefix = typeof(PlantedMeasurements).FullName + ".";
        var failure = await Assert.ThrowsAnyAsync<XunitException>(() => GcIsolatedAllocation.RunChildrenAsync(
            typeof(GcIsolatedAllocationTests).Assembly,
            [
                prefix + nameof(PlantedMeasurements.FailsFirst),
                prefix + nameof(PlantedMeasurements.Completes),
                prefix + nameof(PlantedMeasurements.FailsLater),
                prefix + nameof(PlantedMeasurements.FailsLast),
            ],
            keepDiagnostics: false));

        var lines = failure.Message.ReplaceLineEndings("\n").Split('\n');
        Assert.Equal("The GC-isolated child exited with 1: 3 of 4 measurements failed and 0 did not complete.", lines[0]);
        Assert.Equal($"failed (3): {prefix}FailsFirst, {prefix}FailsLater, {prefix}FailsLast", lines[1]);
        Assert.Equal($"FAILED {prefix}{nameof(PlantedMeasurements.FailsFirst)}: FailException: planted first failure", lines[2]);
        Assert.Equal($"FAILED {prefix}{nameof(PlantedMeasurements.FailsLater)}: FailException: planted later failure", lines[3]);
        Assert.Equal($"FAILED {prefix}{nameof(PlantedMeasurements.FailsLast)}: FailException: planted last failure", lines[4]);
        Assert.Contains($"\ncompleted (1): {nameof(PlantedMeasurements.Completes)}\n", failure.Message.ReplaceLineEndings("\n"), StringComparison.Ordinal);
    }

    /// <summary>
    /// The child compiles a method that contains a loop before the method's first window, never inside it.
    /// By default a Release build would compile the loop below again by on-stack replacement while it runs,
    /// on the measuring thread (<see cref="GcIsolatedAllocation"/> remarks). Debug code is never tiered, so
    /// there the measurement holds with any setting.
    /// </summary>
    [Fact]
    public Task TheChild_CompilesNoMethodOnTheMeasuringThread_InsideALoopWindow()
        => GcIsolatedAllocation.RunChildrenAsync(
            typeof(GcIsolatedAllocationTests).Assembly,
            [typeof(PlantedMeasurements).FullName + "." + nameof(PlantedMeasurements.LoopWindowCompilesNothing)],
            keepDiagnostics: false);

    /// <summary>Child measurements that fail or complete on purpose, for the tests above.</summary>
    public sealed class PlantedMeasurements
    {
        public void LoopWindowCompilesNothing()
        {
            if (!GcIsolatedAllocation.EnterChild())
                return;
            _ = Spin(1);
            var compiled = JitInfo.GetCompiledMethodCount(currentThread: true);
            _ = Spin(1_000_000);
            var compiledInWindow = JitInfo.GetCompiledMethodCount(currentThread: true) - compiled;
            Assert.Equal(0L, compiledInWindow);
            GcIsolatedAllocation.Complete();
        }

        [MethodImpl(MethodImplOptions.NoInlining)]
        private static long Spin(int count)
        {
            var sum = 0L;
            for (var i = 0; i < count; i++)
                sum += i;
            return sum;
        }

        public void FailsFirst()
        {
            if (!GcIsolatedAllocation.EnterChild())
                return;
            Assert.Fail("planted first failure");
        }

        public void Completes()
        {
            if (!GcIsolatedAllocation.EnterChild())
                return;
            GcIsolatedAllocation.Complete();
        }

        public void FailsLater()
        {
            if (!GcIsolatedAllocation.EnterChild())
                return;
            Assert.Fail("planted later failure");
        }

        public void FailsLast()
        {
            if (!GcIsolatedAllocation.EnterChild())
                return;
            Assert.Fail("planted last failure");
        }
    }
}
