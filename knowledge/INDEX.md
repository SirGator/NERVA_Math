# Modulindex

- [`Knowledge.Foundations.Systems`](lean/Knowledge/Foundations/Systems.lean) — State transitions, histories and invariants (NERVA-FRAME, MATHLIB)
- [`Knowledge.Foundations.Locality`](lean/Knowledge/Foundations/Locality.lean) — Local information and causal dependence (NERVA-COUPLING, MATHLIB)
- [`Knowledge.Mathematics.Dynamics`](lean/Knowledge/Mathematics/Dynamics.lean) — Contraction, attractors and Lyapunov functions (MATHLIB, FADING, HOPFIELD)
- [`Knowledge.Mathematics.Information`](lean/Knowledge/Mathematics/Information.lean) — Finite information, entropy, redundancy and synergy (SHANNON, INFOMORPHIC, MATHLIB)
- [`Knowledge.Mathematics.ControlAndProbability`](lean/Knowledge/Mathematics/ControlAndProbability.lean) — Feedback, bounds, empirical statistics and noise (MATHLIB, ZENKE, NERVA-CORE)
- [`Knowledge.ComputerScience.Automata`](lean/Knowledge/ComputerScience/Automata.lean) — Automata, simulation, finite memory and online tasks (MATHLIB, NERVA-FRAME)
- [`Knowledge.ComputerScience.Networks`](lean/Knowledge/ComputerScience/Networks.lean) — Structural graphs versus functional causal graphs (EFFECTOME, CONNECTOME, MATHLIB)
- [`Knowledge.ArtificialIntelligence.Learning`](lean/Knowledge/ArtificialIntelligence/Learning.lean) — Acquisition, retention and continual plasticity (PLASTICITY, NERVA-FRAME, NERVA-COUPLING)
- [`Knowledge.ArtificialIntelligence.Generalization`](lean/Knowledge/ArtificialIntelligence/Generalization.lean) — Generalization, invariance, ambiguity and pattern completion (CHOLLET, HOPFIELD, MATHLIB)
- [`Knowledge.ArtificialIntelligence.Prediction`](lean/Knowledge/ArtificialIntelligence/Prediction.lean) — Prediction, environmental uncertainty and internal residuals (NERVA-FRAME, CHOLLET, MATHLIB)
- [`Knowledge.Neurobiology.Neurons`](lean/Knowledge/Neurobiology/Neurons.lean) — LIF neurons, dendritic compartments and inhibition (NERVA-CORE, DENDRITES, ENGRAM, INHIBITION)
- [`Knowledge.Neurobiology.Plasticity`](lean/Knowledge/Neurobiology/Plasticity.lean) — STDP, eligibility, metaplasticity and bounded weight changes (STDP, ELIGIBILITY, NERVA-CORE, NERVA-HORIZON)
- [`Knowledge.Neurobiology.Consolidation`](lean/Knowledge/Neurobiology/Consolidation.lean) — Multiscale synapses, tagging, engrams and replay (BENNA, CLS, ENGRAM, TAGGING, NERVA-HORIZON)
- [`Knowledge.Neurobiology.Regulation`](lean/Knowledge/Neurobiology/Regulation.lean) — Homeostasis, inhibitory plasticity and structural regulation (ZENKE, INHIBITION, NERVA-CORE, NERVA-DEFERRED)
- [`Knowledge.Intelligence.Adaptation`](lean/Knowledge/Intelligence/Adaptation.lean) — Skill acquisition, transfer, abstraction and sample efficiency (CHOLLET, LEGG)
- [`Knowledge.Intelligence.Planning`](lean/Knowledge/Intelligence/Planning.lean) — Planning and model-based action (MATHLIB, LEGG)
- [`Knowledge.Intelligence.Metacognition`](lean/Knowledge/Intelligence/Metacognition.lean) — Self-models, calibration and uncertainty (HOT, CHOLLET, AI-CONSCIOUSNESS)
- [`Knowledge.Consciousness.CausalIntegration`](lean/Knowledge/Consciousness/CausalIntegration.lean) — Causal integration and separability (not a proof of experience) (IIT, AI-CONSCIOUSNESS, COGITATE)
- [`Knowledge.Consciousness.AccessAndRecurrence`](lean/Knowledge/Consciousness/AccessAndRecurrence.lean) — Access, recurrence and perturbation indicators (GNWT, RPT, HOT, PCI, COGITATE)
- [`Knowledge.Emergence.LocalToGlobal`](lean/Knowledge/Emergence/LocalToGlobal.lean) — Symmetry, emergence and multistability (NERVA-COUPLING, MATHLIB, HOPFIELD)
- [`Knowledge.CrossDomain.MemoryAndInformation`](lean/Knowledge/CrossDomain/MemoryAndInformation.lean) — Memory capacity, representation and native recall (NERVA-FRAME, CHOLLET, SHANNON)
- [`Knowledge.CrossDomain.PlasticityAndStability`](lean/Knowledge/CrossDomain/PlasticityAndStability.lean) — Linking experiment gates to mathematical constraints (NERVA-DEFERRED, NERVA-RATEFIX, NERVA-COUPLING, PLASTICITY)
- [`Knowledge.CrossDomain.NERVA`](lean/Knowledge/CrossDomain/NERVA.lean) — Abstract NERVA-specific bridge and research targets (NERVA-CORE, NERVA-DEFERRED, NERVA-RATEFIX, NERVA-FRAME)
- [`Knowledge.Counterexamples.MinimalSystems`](lean/Knowledge/Counterexamples/MinimalSystems.lean) — Concrete counterexamples to overstrong claims (NERVA-COUPLING, INFOMORPHIC, MATHLIB)
- [`Knowledge.OpenProblems.ResearchAgenda`](lean/Knowledge/OpenProblems/ResearchAgenda.lean) — Open research statements (not axioms) (NERVA-FRAME, BENNA, AI-CONSCIOUSNESS, COGITATE)
- [`Knowledge.Neurobiology.EmpiricalModels`](lean/Knowledge/Neurobiology/EmpiricalModels.lean) — Operational hypotheses for empirical interventions (INHIBITION, DENDRITES, TAGGING, ENGRAM, CLS)
- [`Knowledge.CrossDomain.NERVAReportedData`](lean/Knowledge/CrossDomain/NERVAReportedData.lean) — Published NERVA counts and arithmetic consequences (NERVA-DEFERRED, NERVA-RATEFIX)

# Deklarationen

- `Knowledge.Foundations.Systems.System` — definition_or_model
- `Knowledge.Foundations.Systems.runFrom` — definition_or_model
- `Knowledge.Foundations.Systems.run` — definition_or_model
- `Knowledge.Foundations.Systems.Reachable` — definition_or_model
- `Knowledge.Foundations.Systems.Invariant` — definition_or_model
- `Knowledge.Foundations.Systems.StepClosed` — definition_or_model
- `Knowledge.Foundations.Systems.ObservationallyEquivalent` — definition_or_model
- `Knowledge.Foundations.Systems.Distinguishable` — definition_or_model
- `Knowledge.Foundations.Systems.runFrom_nil` — proof_draft
- `Knowledge.Foundations.Systems.runFrom_cons` — proof_draft
- `Knowledge.Foundations.Systems.runFrom_append` — proof_draft
- `Knowledge.Foundations.Systems.reachable_initial` — proof_draft
- `Knowledge.Foundations.Systems.reachable_step` — proof_draft
- `Knowledge.Foundations.Systems.run_preserves` — proof_draft
- `Knowledge.Foundations.Systems.invariant_induction` — proof_draft
- `Knowledge.Foundations.Systems.indistinguishable_same_state` — proof_draft
- `Knowledge.Foundations.Systems.obs_equiv_symm` — proof_draft
- `Knowledge.Foundations.Systems.obs_equiv_trans` — proof_draft
- `Knowledge.Foundations.Systems.history_collision` — proof_draft
- `Knowledge.Foundations.Locality.LocalRule` — definition_or_model
- `Knowledge.Foundations.Locality.Induced` — definition_or_model
- `Knowledge.Foundations.Locality.FactorsThrough` — definition_or_model
- `Knowledge.Foundations.Locality.FiberConstant` — definition_or_model
- `Knowledge.Foundations.Locality.ChannelIndependent` — definition_or_model
- `Knowledge.Foundations.Locality.LocalOn` — definition_or_model
- `Knowledge.Foundations.Locality.local_observation_collision` — proof_draft
- `Knowledge.Foundations.Locality.factor_implies_fiber` — proof_draft
- `Knowledge.Foundations.Locality.impossible_local_target` — proof_draft
- `Knowledge.Foundations.Locality.independence_is_singleton_locality` — proof_draft
- `Knowledge.Foundations.Locality.HasExternalFeedback` — definition_or_model
- `Knowledge.Foundations.Locality.FeedbackFree` — definition_or_model
- `Knowledge.Foundations.Locality.feedback_free_not_external` — proof_draft
- `Knowledge.Foundations.Locality.CausalInfluence` — definition_or_model
- `Knowledge.Foundations.Locality.nonneighbor_no_one_step_influence` — proof_draft
- `Knowledge.Mathematics.Dynamics.iterate` — definition_or_model
- `Knowledge.Mathematics.Dynamics.Fixed` — definition_or_model
- `Knowledge.Mathematics.Dynamics.ForwardInvariant` — definition_or_model
- `Knowledge.Mathematics.Dynamics.Contracting` — definition_or_model
- `Knowledge.Mathematics.Dynamics.PersistentSeparation` — definition_or_model
- `Knowledge.Mathematics.Dynamics.LyapunovNonincrease` — definition_or_model
- `Knowledge.Mathematics.Dynamics.AttractedTo` — definition_or_model
- `Knowledge.Mathematics.Dynamics.Basin` — definition_or_model
- `Knowledge.Mathematics.Dynamics.fixed_iterate` — proof_draft
- `Knowledge.Mathematics.Dynamics.invariant_iterate` — proof_draft
- `Knowledge.Mathematics.Dynamics.contraction_bound` — proof_draft
- `Knowledge.Mathematics.Dynamics.two_fixed_points_not_contracting` — proof_draft
- `Knowledge.Mathematics.Dynamics.lyapunov_iterate` — proof_draft
- `Knowledge.Mathematics.Dynamics.FadingMemoryClaim` — open_proposition
- `Knowledge.Mathematics.Dynamics.NoPersistentSeparationClaim` — open_proposition
- `Knowledge.Mathematics.Dynamics.RobustBasinTarget` — open_proposition
- `Knowledge.Mathematics.Information.CollisionFree` — definition_or_model
- `Knowledge.Mathematics.Information.Lossless` — definition_or_model
- `Knowledge.Mathematics.Information.HasCollision` — definition_or_model
- `Knowledge.Mathematics.Information.entropyTerm` — definition_or_model
- `Knowledge.Mathematics.Information.entropy` — definition_or_model
- `Knowledge.Mathematics.Information.ProbabilityMass` — definition_or_model
- `Knowledge.Mathematics.Information.marginalLeft` — definition_or_model
- `Knowledge.Mathematics.Information.marginalRight` — definition_or_model
- `Knowledge.Mathematics.Information.mutualInformation` — definition_or_model
- `Knowledge.Mathematics.Information.Independent` — definition_or_model
- `Knowledge.Mathematics.Information.stateBits` — definition_or_model
- `Knowledge.Mathematics.Information.lossless_injective` — proof_draft
- `Knowledge.Mathematics.Information.collision_impossible_lossless` — proof_draft
- `Knowledge.Mathematics.Information.finite_capacity` — proof_draft
- `Knowledge.Mathematics.Information.postprocessing_cannot_split` — proof_draft
- `Knowledge.Mathematics.Information.entropy_term_zero` — proof_draft
- `Knowledge.Mathematics.Information.entropy_term_one` — proof_draft
- `Knowledge.Mathematics.Information.EntropyNonnegativeClaim` — open_proposition
- `Knowledge.Mathematics.Information.EntropyCapacityClaim` — open_proposition
- `Knowledge.Mathematics.Information.MutualInformationNonnegativeClaim` — open_proposition
- `Knowledge.Mathematics.Information.IndependenceZeroMIClaim` — open_proposition
- `Knowledge.Mathematics.Information.PID` — definition_or_model
- `Knowledge.Mathematics.Information.PIDConsistent` — definition_or_model
- `Knowledge.Mathematics.Information.pid_balance` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.clamp` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.InBounds` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.convexStep` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.homeostaticStep` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.squaredError` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.mean` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.centered` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.covariance` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.clamp_bounds` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.clamp_identity` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.convex_step_bounds` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.homeostasis_error` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.homeostasis_equilibrium` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.square_error_nonnegative` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.square_error_zero` — proof_draft
- `Knowledge.Mathematics.ControlAndProbability.NoiseRobustTarget` — open_proposition
- `Knowledge.Mathematics.ControlAndProbability.BiasCorrected` — definition_or_model
- `Knowledge.Mathematics.ControlAndProbability.unbiased_subtraction` — proof_draft
- `Knowledge.ComputerScience.Automata.Accepts` — definition_or_model
- `Knowledge.ComputerScience.Automata.Recognizes` — definition_or_model
- `Knowledge.ComputerScience.Automata.RightEquivalent` — definition_or_model
- `Knowledge.ComputerScience.Automata.Simulates` — definition_or_model
- `Knowledge.ComputerScience.Automata.equal_state_right_equivalence` — proof_draft
- `Knowledge.ComputerScience.Automata.simulation_run` — proof_draft
- `Knowledge.ComputerScience.Automata.simulation_outputs` — proof_draft
- `Knowledge.ComputerScience.Automata.StepBudget` — definition_or_model
- `Knowledge.ComputerScience.Automata.linear_budget` — proof_draft
- `Knowledge.ComputerScience.Automata.BoundedMemory` — definition_or_model
- `Knowledge.ComputerScience.Automata.ExactOnlineTask` — definition_or_model
- `Knowledge.ComputerScience.Automata.task_collision_impossible` — proof_draft
- `Knowledge.ComputerScience.Networks.Edge` — definition_or_model
- `Knowledge.ComputerScience.Networks.Reach` — definition_or_model
- `Knowledge.ComputerScience.Networks.OutDegree` — definition_or_model
- `Knowledge.ComputerScience.Networks.InDegree` — definition_or_model
- `Knowledge.ComputerScience.Networks.EdgeCount` — definition_or_model
- `Knowledge.ComputerScience.Networks.SameOn` — definition_or_model
- `Knowledge.ComputerScience.Networks.GraphLocal` — definition_or_model
- `Knowledge.ComputerScience.Networks.HasDirectedCycle` — definition_or_model
- `Knowledge.ComputerScience.Networks.IsolatedPartition` — definition_or_model
- `Knowledge.ComputerScience.Networks.partition_one_step` — proof_draft
- `Knowledge.ComputerScience.Networks.graph_local_no_inputs_constant` — proof_draft
- `Knowledge.ComputerScience.Networks.EffectiveEdge` — definition_or_model
- `Knowledge.ComputerScience.Networks.effective_edge_requires_structural_edge` — proof_draft
- `Knowledge.ComputerScience.Networks.SparseBudget` — definition_or_model
- `Knowledge.ComputerScience.Networks.FinitePropagationClaim` — open_proposition
- `Knowledge.ArtificialIntelligence.Learning.Learner` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.Loss` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.Acquisition` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.Retention` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.Forgetting` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.SelectiveAcquisition` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.JointAcquisition` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.PlasticAt` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.Frozen` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.StablePlasticity` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.BoundedScore` — definition_or_model
- `Knowledge.ArtificialIntelligence.Learning.acquisition_changes_state` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.frozen_no_plasticity` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.retention_excludes_large_forgetting` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.retention_composes` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.joint_old_score_lower` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.bounded_acquisition_gap` — proof_draft
- `Knowledge.ArtificialIntelligence.Learning.LifelongLearningTarget` — open_proposition
- `Knowledge.ArtificialIntelligence.Generalization.Consistent` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.ObservationalAgreement` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.UnseenDisagreement` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.Generalizes` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.RepresentationInvariant` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.Equivariant` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.SufficientRepresentation` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.PatternCompletion` — definition_or_model
- `Knowledge.ArtificialIntelligence.Generalization.conflicting_unseen_targets` — proof_draft
- `Knowledge.ArtificialIntelligence.Generalization.representation_collision` — proof_draft
- `Knowledge.ArtificialIntelligence.Generalization.invariant_readout` — proof_draft
- `Knowledge.ArtificialIntelligence.Generalization.equivariance_composition` — proof_draft
- `Knowledge.ArtificialIntelligence.Generalization.ambiguous_cue_impossible` — proof_draft
- `Knowledge.ArtificialIntelligence.Generalization.FewShotTarget` — open_proposition
- `Knowledge.ArtificialIntelligence.Prediction.Predictor` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.Predicts` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.DeterministicEnvironment` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.PerfectPredictor` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.perfect_predictor_requires_unique_next` — proof_draft
- `Knowledge.ArtificialIntelligence.Prediction.BoundedPrediction` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.Accurate` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.bounded_prediction_limits_environment` — proof_draft
- `Knowledge.ArtificialIntelligence.Prediction.residual` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.update` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.residual_after_update` — proof_draft
- `Knowledge.ArtificialIntelligence.Prediction.perfect_prediction_no_residual` — proof_draft
- `Knowledge.ArtificialIntelligence.Prediction.InternalError` — definition_or_model
- `Knowledge.ArtificialIntelligence.Prediction.PredictionImprovementTarget` — open_proposition
- `Knowledge.Neurobiology.Neurons.LIF` — definition_or_model
- `Knowledge.Neurobiology.Neurons.integrate` — definition_or_model
- `Knowledge.Neurobiology.Neurons.fires` — definition_or_model
- `Knowledge.Neurobiology.Neurons.advance` — definition_or_model
- `Knowledge.Neurobiology.Neurons.synapticDrive` — definition_or_model
- `Knowledge.Neurobiology.Neurons.compartmentDrive` — definition_or_model
- `Knowledge.Neurobiology.Neurons.inhibitoryBalance` — definition_or_model
- `Knowledge.Neurobiology.Neurons.equal_total_drive_equal_integration` — proof_draft
- `Knowledge.Neurobiology.Neurons.inhibition_decreases_drive` — proof_draft
- `Knowledge.Neurobiology.Neurons.subthreshold_no_fire` — proof_draft
- `Knowledge.Neurobiology.Neurons.suprathreshold_fire` — proof_draft
- `Knowledge.Neurobiology.Neurons.reset_below_threshold` — proof_draft
- `Knowledge.Neurobiology.Neurons.DendriticIsolation` — definition_or_model
- `Knowledge.Neurobiology.Neurons.ExcitabilityAllocationHypothesis` — open_proposition
- `Knowledge.Neurobiology.Neurons.SparseActivityTarget` — open_proposition
- `Knowledge.Neurobiology.Plasticity.stdp` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.eligibility` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.modulatedUpdate` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.hebb` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.oja` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.bcm` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.softUpdate` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.depressionPressure` — definition_or_model
- `Knowledge.Neurobiology.Plasticity.stdp_zero` — proof_draft
- `Knowledge.Neurobiology.Plasticity.stdp_positive` — proof_draft
- `Knowledge.Neurobiology.Plasticity.stdp_negative` — proof_draft
- `Knowledge.Neurobiology.Plasticity.no_event_decay` — proof_draft
- `Knowledge.Neurobiology.Plasticity.modulation_zero` — proof_draft
- `Knowledge.Neurobiology.Plasticity.eligibility_zero` — proof_draft
- `Knowledge.Neurobiology.Plasticity.hebb_zero_pre` — proof_draft
- `Knowledge.Neurobiology.Plasticity.bcm_threshold` — proof_draft
- `Knowledge.Neurobiology.Plasticity.soft_update_zero` — proof_draft
- `Knowledge.Neurobiology.Plasticity.soft_update_up` — proof_draft
- `Knowledge.Neurobiology.Plasticity.depression_inactive_above_threshold` — proof_draft
- `Knowledge.Neurobiology.Plasticity.depression_strict_below_threshold` — proof_draft
- `Knowledge.Neurobiology.Plasticity.MaskedKernelExpectationClaim` — open_proposition
- `Knowledge.Neurobiology.Plasticity.LocalMetaplasticityTarget` — open_proposition
- `Knowledge.Neurobiology.Consolidation.Synapse` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.update` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.disagreement` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.retentionStep` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.tagStep` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.capture` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.Engram` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.Overlap` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.DisjointEngrams` — definition_or_model
- `Knowledge.Neurobiology.Consolidation.disagreement_update` — proof_draft
- `Knowledge.Neurobiology.Consolidation.no_pressure_equilibrium` — proof_draft
- `Knowledge.Neurobiology.Consolidation.weighted_total_change` — proof_draft
- `Knowledge.Neurobiology.Consolidation.retention_iterated` — proof_draft
- `Knowledge.Neurobiology.Consolidation.no_capture_below_threshold` — proof_draft
- `Knowledge.Neurobiology.Consolidation.disjoint_no_overlap` — proof_draft
- `Knowledge.Neurobiology.Consolidation.LongTermStorageHypothesis` — open_proposition
- `Knowledge.Neurobiology.Consolidation.ReplayBenefitHypothesis` — open_proposition
- `Knowledge.Neurobiology.Consolidation.ConsolidationPlasticityTarget` — open_proposition
- `Knowledge.Neurobiology.Regulation.rateStep` — definition_or_model
- `Knowledge.Neurobiology.Regulation.rateError` — definition_or_model
- `Knowledge.Neurobiology.Regulation.inhibitoryUpdate` — definition_or_model
- `Knowledge.Neurobiology.Regulation.gain` — definition_or_model
- `Knowledge.Neurobiology.Regulation.budget` — definition_or_model
- `Knowledge.Neurobiology.Regulation.Budgeted` — definition_or_model
- `Knowledge.Neurobiology.Regulation.structuralStep` — definition_or_model
- `Knowledge.Neurobiology.Regulation.PruningAllowed` — definition_or_model
- `Knowledge.Neurobiology.Regulation.rate_fixed` — proof_draft
- `Knowledge.Neurobiology.Regulation.rate_error_factor` — proof_draft
- `Knowledge.Neurobiology.Regulation.inhibition_increase` — proof_draft
- `Knowledge.Neurobiology.Regulation.modulator_silences` — proof_draft
- `Knowledge.Neurobiology.Regulation.growth_above_threshold` — proof_draft
- `Knowledge.Neurobiology.Regulation.growth_retains_existing` — proof_draft
- `Knowledge.Neurobiology.Regulation.CompetitionDoesNotReviveTarget` — open_proposition
- `Knowledge.Neurobiology.Regulation.BalancedActivityTarget` — open_proposition
- `Knowledge.Neurobiology.Regulation.HomeostasisPlasticityCompatibilityHypothesis` — open_proposition
- `Knowledge.Intelligence.Adaptation.Task` — definition_or_model
- `Knowledge.Intelligence.Adaptation.Solves` — definition_or_model
- `Knowledge.Intelligence.Adaptation.SkillSet` — definition_or_model
- `Knowledge.Intelligence.Adaptation.Adaptive` — definition_or_model
- `Knowledge.Intelligence.Adaptation.Transfer` — definition_or_model
- `Knowledge.Intelligence.Adaptation.SampleEfficient` — definition_or_model
- `Knowledge.Intelligence.Adaptation.Abstracts` — definition_or_model
- `Knowledge.Intelligence.Adaptation.abstract_reflexivity` — proof_draft
- `Knowledge.Intelligence.Adaptation.abstract_transitivity` — proof_draft
- `Knowledge.Intelligence.Adaptation.larger_budget_preserves_efficiency` — proof_draft
- `Knowledge.Intelligence.Adaptation.larger_task_set_monotone` — proof_draft
- `Knowledge.Intelligence.Adaptation.ZeroShotTarget` — open_proposition
- `Knowledge.Intelligence.Adaptation.GeneralIntelligenceTarget` — open_proposition
- `Knowledge.Intelligence.Planning.Plan` — definition_or_model
- `Knowledge.Intelligence.Planning.Achievable` — definition_or_model
- `Knowledge.Intelligence.Planning.BoundedPlan` — definition_or_model
- `Knowledge.Intelligence.Planning.WorldModelCorrect` — definition_or_model
- `Knowledge.Intelligence.Planning.Policy` — definition_or_model
- `Knowledge.Intelligence.Planning.rollout` — definition_or_model
- `Knowledge.Intelligence.Planning.goal_now_achievable` — proof_draft
- `Knowledge.Intelligence.Planning.bounded_implies_achievable` — proof_draft
- `Knowledge.Intelligence.Planning.plan_append` — proof_draft
- `Knowledge.Intelligence.Planning.exact_model_plan` — proof_draft
- `Knowledge.Intelligence.Planning.ContingentPolicyTarget` — open_proposition
- `Knowledge.Intelligence.Planning.CostDominates` — definition_or_model
- `Knowledge.Intelligence.Planning.OptimalPlanTarget` — open_proposition
- `Knowledge.Intelligence.Metacognition.ErrorIndicator` — definition_or_model
- `Knowledge.Intelligence.Metacognition.CalibrationBin` — definition_or_model
- `Knowledge.Intelligence.Metacognition.SelfStateModel` — definition_or_model
- `Knowledge.Intelligence.Metacognition.ErrorDetects` — definition_or_model
- `Knowledge.Intelligence.Metacognition.ConfidenceValid` — definition_or_model
- `Knowledge.Intelligence.Metacognition.self_model_collision` — proof_draft
- `Knowledge.Intelligence.Metacognition.detector_identifies_error` — proof_draft
- `Knowledge.Intelligence.Metacognition.SelectiveAbstentionTarget` — open_proposition
- `Knowledge.Intelligence.Metacognition.UncertaintyDiscriminationHypothesis` — open_proposition
- `Knowledge.Consciousness.CausalIntegration.Influence` — definition_or_model
- `Knowledge.Consciousness.CausalIntegration.Separable` — definition_or_model
- `Knowledge.Consciousness.CausalIntegration.CrossInfluence` — definition_or_model
- `Knowledge.Consciousness.CausalIntegration.IrreducibleAcrossCuts` — definition_or_model
- `Knowledge.Consciousness.CausalIntegration.IntegrationProxy` — definition_or_model
- `Knowledge.Consciousness.CausalIntegration.separation_excludes_cross_influence` — proof_draft
- `Knowledge.Consciousness.CausalIntegration.integration_proxy_zero` — proof_draft
- `Knowledge.Consciousness.CausalIntegration.positive_cut_difference` — proof_draft
- `Knowledge.Consciousness.CausalIntegration.PhenomenalConsciousnessHypothesis` — open_proposition
- `Knowledge.Consciousness.CausalIntegration.IITBridgeProblem` — open_proposition
- `Knowledge.Consciousness.AccessAndRecurrence.Accessible` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.GloballyAccessible` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.Broadcast` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.Recurrent` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.PerturbationResponse` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.PersistentAccess` — definition_or_model
- `Knowledge.Consciousness.AccessAndRecurrence.same_state_not_accessible` — proof_draft
- `Knowledge.Consciousness.AccessAndRecurrence.access_subset` — proof_draft
- `Knowledge.Consciousness.AccessAndRecurrence.persistent_implies_initial_access` — proof_draft
- `Knowledge.Consciousness.AccessAndRecurrence.WorkspaceHypothesis` — open_proposition
- `Knowledge.Consciousness.AccessAndRecurrence.RecurrenceNecessityHypothesis` — open_proposition
- `Knowledge.Consciousness.AccessAndRecurrence.HigherOrderHypothesis` — open_proposition
- `Knowledge.Consciousness.AccessAndRecurrence.PerturbationalProxyTarget` — open_proposition
- `Knowledge.Emergence.LocalToGlobal.GlobalProperty` — definition_or_model
- `Knowledge.Emergence.LocalToGlobal.EmergentUnder` — definition_or_model
- `Knowledge.Emergence.LocalToGlobal.SymmetricUpdate` — definition_or_model
- `Knowledge.Emergence.LocalToGlobal.SymmetricState` — definition_or_model
- `Knowledge.Emergence.LocalToGlobal.Bistable` — definition_or_model
- `Knowledge.Emergence.LocalToGlobal.symmetry_preserved` — proof_draft
- `Knowledge.Emergence.LocalToGlobal.symmetry_preserved_iterated` — proof_draft
- `Knowledge.Emergence.LocalToGlobal.no_symmetry_breaking` — proof_draft
- `Knowledge.Emergence.LocalToGlobal.fixed_no_emergence` — proof_draft
- `Knowledge.Emergence.LocalToGlobal.bistability_excludes_contraction` — proof_draft
- `Knowledge.Emergence.LocalToGlobal.EmergentAssignmentTarget` — open_proposition
- `Knowledge.Emergence.LocalToGlobal.RobustEmergenceTarget` — open_proposition
- `Knowledge.CrossDomain.MemoryAndInformation.HistoryMemory` — definition_or_model
- `Knowledge.CrossDomain.MemoryAndInformation.history_collision_rules_out_memory` — proof_draft
- `Knowledge.CrossDomain.MemoryAndInformation.finite_memory_history_bound` — proof_draft
- `Knowledge.CrossDomain.MemoryAndInformation.ContextualMemory` — definition_or_model
- `Knowledge.CrossDomain.MemoryAndInformation.contextual_representation_collision` — proof_draft
- `Knowledge.CrossDomain.MemoryAndInformation.NativeRecall` — definition_or_model
- `Knowledge.CrossDomain.MemoryAndInformation.Decodability` — definition_or_model
- `Knowledge.CrossDomain.MemoryAndInformation.DecoderFreeRecallTarget` — open_proposition
- `Knowledge.CrossDomain.PlasticityAndStability.GapAgainstControls` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.NoBlankIncrease` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.NativeAssociationGate` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.balanced_equal_fails` — proof_draft
- `Knowledge.CrossDomain.PlasticityAndStability.no_response_fails` — proof_draft
- `Knowledge.CrossDomain.PlasticityAndStability.joint_gate_requires_both` — proof_draft
- `Knowledge.CrossDomain.PlasticityAndStability.Interference` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.retention_excludes_interference` — proof_draft
- `Knowledge.CrossDomain.PlasticityAndStability.CausalRescue` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.MatchedExposure` — definition_or_model
- `Knowledge.CrossDomain.PlasticityAndStability.LocalInformationSufficiencyTarget` — open_proposition
- `Knowledge.CrossDomain.PlasticityAndStability.StabilityPlasticityTradeoffClaim` — open_proposition
- `Knowledge.CrossDomain.NERVA.State` — definition_or_model
- `Knowledge.CrossDomain.NERVA.WeightBounded` — definition_or_model
- `Knowledge.CrossDomain.NERVA.SilentEdgesStayZero` — definition_or_model
- `Knowledge.CrossDomain.NERVA.LocalSynapticView` — definition_or_model
- `Knowledge.CrossDomain.NERVA.SynapticLocal` — definition_or_model
- `Knowledge.CrossDomain.NERVA.StructuralChange` — definition_or_model
- `Knowledge.CrossDomain.NERVA.NativeDrive` — definition_or_model
- `Knowledge.CrossDomain.NERVA.SameWeights` — definition_or_model
- `Knowledge.CrossDomain.NERVA.fixed_weights_preserve_bounds` — proof_draft
- `Knowledge.CrossDomain.NERVA.same_edges_no_structural_change` — proof_draft
- `Knowledge.CrossDomain.NERVA.RustLeanRefinementTarget` — open_proposition
- `Knowledge.CrossDomain.NERVA.CombinedRuleStabilityTarget` — open_proposition
- `Knowledge.CrossDomain.NERVA.EmergentTopologyTarget` — open_proposition
- `Knowledge.CrossDomain.NERVA.DeferredGrowthBenefitHypothesis` — open_proposition
- `Knowledge.CrossDomain.NERVA.RateFixBenefitHypothesis` — open_proposition
- `Knowledge.Counterexamples.MinimalSystems.coupled` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.firstState` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.zeroState` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.coupled_is_local_on_full_neighborhood` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.coupled_not_channel_independent` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.local_does_not_imply_independent` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.erased` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.erased_collapses_distinction` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.erased_not_injective` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.targetA` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.targetB` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.same_training_different_test` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.symmetricZero` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.swap` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.increment` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.symmetric_increment` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.symmetric_initial` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.symmetric_network_cannot_break_symmetry` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.xor` — definition_or_model
- `Knowledge.Counterexamples.MinimalSystems.xor_single_input_ambiguous` — proof_draft
- `Knowledge.Counterexamples.MinimalSystems.xor_requires_more_than_left_input` — proof_draft
- `Knowledge.OpenProblems.ResearchAgenda.PersistentMemoryProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.PlasticityWithoutInterferenceProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.EmergentAssignmentProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.BoundedLifelongLearningProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.ReplayWithoutExternalLabelsProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.CausalMechanismNecessityProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.RobustGeneralizationProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.CrossScaleConsistencyProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.JointMemoryAndIntegrationProblem` — open_proposition
- `Knowledge.OpenProblems.ResearchAgenda.ConsciousnessIndicatorValidityProblem` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.Comparison` — definition_or_model
- `Knowledge.Neurobiology.EmpiricalModels.PositiveEffect` — definition_or_model
- `Knowledge.Neurobiology.EmpiricalModels.NegativeEffect` — definition_or_model
- `Knowledge.Neurobiology.EmpiricalModels.NullDifference` — definition_or_model
- `Knowledge.Neurobiology.EmpiricalModels.InhibitoryPlasticityBalanceHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.DendriticCompartmentSelectivityHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.SynapticTagCaptureHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.EngramExcitabilityAllocationHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.ReplayRetentionHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.ModulatorTimingHypothesis` — open_proposition
- `Knowledge.Neurobiology.EmpiricalModels.null_not_positive` — proof_draft
- `Knowledge.Neurobiology.EmpiricalModels.opposing_effects_incompatible` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.Arm` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.immediate` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.lead` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.deferred` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.deferredLead` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.nativeRate` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.correctedRate` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.aSilent` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.bSilent` — definition_or_model
- `Knowledge.CrossDomain.NERVAReportedData.no_joint_hit_deferred_experiment` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.immediate_more_b_hits_than_deferred` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.immediate_more_a_hits_than_deferred` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.ratefix_same_reported_hits` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.most_a_pools_silent` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.most_b_pools_silent` — proof_draft
- `Knowledge.CrossDomain.NERVAReportedData.GeneralizesBeyondReportedSeedsHypothesis` — open_proposition

## Neue Module v0.2

### [Knowledge.ArtificialIntelligence.AssociativeRecall](lean/Knowledge/ArtificialIntelligence/AssociativeRecall.lean)

- `Knowledge.ArtificialIntelligence.AssociativeRecall.StrictWinner` — definition_or_model
- `Knowledge.ArtificialIntelligence.AssociativeRecall.ScorePerturbation` — definition_or_model
- `Knowledge.ArtificialIntelligence.AssociativeRecall.NativeRecall` — definition_or_model
- `Knowledge.ArtificialIntelligence.AssociativeRecall.AssociationSet` — definition_or_model
- `Knowledge.ArtificialIntelligence.AssociativeRecall.winner_unique` — proof_draft
- `Knowledge.ArtificialIntelligence.AssociativeRecall.winner_robust` — proof_draft
- `Knowledge.ArtificialIntelligence.AssociativeRecall.incompatible_associations` — proof_draft
- `Knowledge.ArtificialIntelligence.AssociativeRecall.recall_implies_injective_when_readout` — proof_draft
- `Knowledge.ArtificialIntelligence.AssociativeRecall.NoiseRobustRecallTarget` — open_proposition

### [Knowledge.ArtificialIntelligence.ContinualCapacity](lean/Knowledge/ArtificialIntelligence/ContinualCapacity.lean)

- `Knowledge.ArtificialIntelligence.ContinualCapacity.RetainsAll` — definition_or_model
- `Knowledge.ArtificialIntelligence.ContinualCapacity.AcquisitionOn` — definition_or_model
- `Knowledge.ArtificialIntelligence.ContinualCapacity.SequentialRetention` — definition_or_model
- `Knowledge.ArtificialIntelligence.ContinualCapacity.ForgettingAmount` — definition_or_model
- `Knowledge.ArtificialIntelligence.ContinualCapacity.StableTask` — definition_or_model
- `Knowledge.ArtificialIntelligence.ContinualCapacity.retention_subset` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.retention_union` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.positive_acquisition_changes_state` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.forgetting_nonnegative` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.improvement_zero_forgetting` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.retention_at_acquisition` — proof_draft
- `Knowledge.ArtificialIntelligence.ContinualCapacity.BoundedContinualCapacityProblem` — open_proposition

### [Knowledge.ArtificialIntelligence.CreditAssignment](lean/Knowledge/ArtificialIntelligence/CreditAssignment.lean)

- `Knowledge.ArtificialIntelligence.CreditAssignment.CreditSufficient` — definition_or_model
- `Knowledge.ArtificialIntelligence.CreditAssignment.CreditRule` — definition_or_model
- `Knowledge.ArtificialIntelligence.CreditAssignment.trace` — definition_or_model
- `Knowledge.ArtificialIntelligence.CreditAssignment.DecayOnly` — definition_or_model
- `Knowledge.ArtificialIntelligence.CreditAssignment.rule_requires_credit` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.ambiguous_credit_impossible` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.trace_empty` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.trace_two` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.trace_order_difference` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.decay_succ` — proof_draft
- `Knowledge.ArtificialIntelligence.CreditAssignment.DelayedCreditTarget` — open_proposition

### [Knowledge.ArtificialIntelligence.PredictiveCoding](lean/Knowledge/ArtificialIntelligence/PredictiveCoding.lean)

- `Knowledge.ArtificialIntelligence.PredictiveCoding.prediction` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveCoding.residual` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveCoding.localUpdate` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveCoding.loss` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveCoding.hierarchyResidual` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveCoding.residual_update` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveCoding.perfect_fixed` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveCoding.zero_input_no_update` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveCoding.loss_update` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveCoding.loss_nonincrease` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveCoding.EndogenousResidualTarget` — open_proposition

### [Knowledge.ComputerScience.EventSystems](lean/Knowledge/ComputerScience/EventSystems.lean)

- `Knowledge.ComputerScience.EventSystems.execute` — definition_or_model
- `Knowledge.ComputerScience.EventSystems.Independent` — definition_or_model
- `Knowledge.ComputerScience.EventSystems.ReplayEquivalent` — definition_or_model
- `Knowledge.ComputerScience.EventSystems.CheckpointComplete` — definition_or_model
- `Knowledge.ComputerScience.EventSystems.append_execution` — proof_draft
- `Knowledge.ComputerScience.EventSystems.adjacent_swap` — proof_draft
- `Knowledge.ComputerScience.EventSystems.contextual_swap` — proof_draft
- `Knowledge.ComputerScience.EventSystems.complete_checkpoint_replay` — proof_draft
- `Knowledge.ComputerScience.EventSystems.complete_checkpoint_injective` — proof_draft
- `Knowledge.ComputerScience.EventSystems.BackendEquivalenceTarget` — open_proposition

### [Knowledge.ComputerScience.Propagation](lean/Knowledge/ComputerScience/Propagation.lean)

- `Knowledge.ComputerScience.Propagation.DependsOn` — definition_or_model
- `Knowledge.ComputerScience.Propagation.influenceCone` — definition_or_model
- `Knowledge.ComputerScience.Propagation.evolve` — definition_or_model
- `Knowledge.ComputerScience.Propagation.AgreeOn` — definition_or_model
- `Knowledge.ComputerScience.Propagation.cone_zero` — proof_draft
- `Knowledge.ComputerScience.Propagation.cone_locality` — proof_draft
- `Knowledge.ComputerScience.Propagation.empty_neighborhood_constant` — proof_draft
- `Knowledge.ComputerScience.Propagation.PerturbationReachable` — definition_or_model
- `Knowledge.ComputerScience.Propagation.MinimalLatencyTarget` — open_proposition

### [Knowledge.ComputerScience.Quantization](lean/Knowledge/ComputerScience/Quantization.lean)

- `Knowledge.ComputerScience.Quantization.roundDown` — definition_or_model
- `Knowledge.ComputerScience.Quantization.saturate` — definition_or_model
- `Knowledge.ComputerScience.Quantization.ResolutionCollision` — definition_or_model
- `Knowledge.ComputerScience.Quantization.NumericRefinement` — definition_or_model
- `Knowledge.ComputerScience.Quantization.saturate_upper` — proof_draft
- `Knowledge.ComputerScience.Quantization.saturate_lower` — proof_draft
- `Knowledge.ComputerScience.Quantization.saturate_inside` — proof_draft
- `Knowledge.ComputerScience.Quantization.saturation_collision` — proof_draft
- `Knowledge.ComputerScience.Quantization.collision_not_exact` — proof_draft
- `Knowledge.ComputerScience.Quantization.exact_implies_numeric` — proof_draft

### [Knowledge.Consciousness.GlobalAccess](lean/Knowledge/Consciousness/GlobalAccess.lean)

- `Knowledge.Consciousness.GlobalAccess.broadcast` — definition_or_model
- `Knowledge.Consciousness.GlobalAccess.Receives` — definition_or_model
- `Knowledge.Consciousness.GlobalAccess.UniversalAccess` — definition_or_model
- `Knowledge.Consciousness.GlobalAccess.UsesSignal` — definition_or_model
- `Knowledge.Consciousness.GlobalAccess.open_mask_receives` — proof_draft
- `Knowledge.Consciousness.GlobalAccess.closed_mask_no_receive` — proof_draft
- `Knowledge.Consciousness.GlobalAccess.universal_iff_open` — proof_draft
- `Knowledge.Consciousness.GlobalAccess.ignored_signal_not_used` — proof_draft
- `Knowledge.Consciousness.GlobalAccess.RecurrentBroadcastTarget` — open_proposition

### [Knowledge.Consciousness.OperationalIndicators](lean/Knowledge/Consciousness/OperationalIndicators.lean)

- `Knowledge.Consciousness.OperationalIndicators.IndicatorSufficient` — definition_or_model
- `Knowledge.Consciousness.OperationalIndicators.classifierSound` — definition_or_model
- `Knowledge.Consciousness.OperationalIndicators.IndicatorAgreement` — definition_or_model
- `Knowledge.Consciousness.OperationalIndicators.PerturbationalDiversity` — definition_or_model
- `Knowledge.Consciousness.OperationalIndicators.classifier_requires_sufficiency` — proof_draft
- `Knowledge.Consciousness.OperationalIndicators.proxy_collision_impossible` — proof_draft
- `Knowledge.Consciousness.OperationalIndicators.agreement_trans` — proof_draft
- `Knowledge.Consciousness.OperationalIndicators.PhenomenalBridgeProblem` — open_proposition

### [Knowledge.Consciousness.TemporalIntegration](lean/Knowledge/Consciousness/TemporalIntegration.lean)

- `Knowledge.Consciousness.TemporalIntegration.Instantaneous` — definition_or_model
- `Knowledge.Consciousness.TemporalIntegration.ContextDependence` — definition_or_model
- `Knowledge.Consciousness.TemporalIntegration.windowed` — definition_or_model
- `Knowledge.Consciousness.TemporalIntegration.WindowLimited` — definition_or_model
- `Knowledge.Consciousness.TemporalIntegration.instantaneous_excludes_context` — proof_draft
- `Knowledge.Consciousness.TemporalIntegration.zero_window_constant` — proof_draft
- `Knowledge.Consciousness.TemporalIntegration.prefix_memory_example` — proof_draft
- `Knowledge.Consciousness.TemporalIntegration.TemporalBindingTarget` — open_proposition

### [Knowledge.Counterexamples.MechanismLimits](lean/Knowledge/Counterexamples/MechanismLimits.lean)

- `Knowledge.Counterexamples.MechanismLimits.stableToggle` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.constantRead` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.identityRead` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.sameRateA` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.sameRateB` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.hiddenFlip` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.oneBitRead` — definition_or_model
- `Knowledge.Counterexamples.MechanismLimits.toggle_no_fixed` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.toggle_period_two` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.bounded_does_not_imply_fixed` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.equal_count_different_sequence` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.hidden_dynamics_invisible` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.hidden_dynamics_not_static` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.identical_observation_distinct_state` — proof_draft
- `Knowledge.Counterexamples.MechanismLimits.access_not_use` — proof_draft

### [Knowledge.CrossDomain.CausalRecall](lean/Knowledge/CrossDomain/CausalRecall.lean)

- `Knowledge.CrossDomain.CausalRecall.Probe` — definition_or_model
- `Knowledge.CrossDomain.CausalRecall.Pass` — definition_or_model
- `Knowledge.CrossDomain.CausalRecall.Rescue` — definition_or_model
- `Knowledge.CrossDomain.CausalRecall.NecessityEvidence` — definition_or_model
- `Knowledge.CrossDomain.CausalRecall.blank_failure` — proof_draft
- `Knowledge.CrossDomain.CausalRecall.equal_balanced_fails` — proof_draft
- `Knowledge.CrossDomain.CausalRecall.stricter_pass_implies_looser` — proof_draft
- `Knowledge.CrossDomain.CausalRecall.rescue_requires_changed_probe` — proof_draft
- `Knowledge.CrossDomain.CausalRecall.SelectiveRescueTarget` — open_proposition

### [Knowledge.CrossDomain.ConsolidationBounds](lean/Knowledge/CrossDomain/ConsolidationBounds.lean)

- `Knowledge.CrossDomain.ConsolidationBounds.fastStep` — definition_or_model
- `Knowledge.CrossDomain.ConsolidationBounds.slowStep` — definition_or_model
- `Knowledge.CrossDomain.ConsolidationBounds.conserved` — definition_or_model
- `Knowledge.CrossDomain.ConsolidationBounds.total_change` — proof_draft
- `Knowledge.CrossDomain.ConsolidationBounds.slow_not_immune` — proof_draft
- `Knowledge.CrossDomain.ConsolidationBounds.disagreement` — proof_draft
- `Knowledge.CrossDomain.ConsolidationBounds.zero_slow_rate_preserves` — proof_draft
- `Knowledge.CrossDomain.ConsolidationBounds.balanced_pressure_preserves_total` — proof_draft
- `Knowledge.CrossDomain.ConsolidationBounds.SelectiveConsolidationTarget` — open_proposition

### [Knowledge.CrossDomain.LocalInformationChains](lean/Knowledge/CrossDomain/LocalInformationChains.lean)

- `Knowledge.CrossDomain.LocalInformationChains.LocalRealizable` — definition_or_model
- `Knowledge.CrossDomain.LocalInformationChains.expandedView` — definition_or_model
- `Knowledge.CrossDomain.LocalInformationChains.ContextResolves` — definition_or_model
- `Knowledge.CrossDomain.LocalInformationChains.local_expansion_preserves_realizability` — proof_draft
- `Knowledge.CrossDomain.LocalInformationChains.expanded_collision_impossible` — proof_draft
- `Knowledge.CrossDomain.LocalInformationChains.context_must_resolve` — proof_draft
- `Knowledge.CrossDomain.LocalInformationChains.MinimalContextTarget` — open_proposition

### [Knowledge.CrossDomain.ObservabilityAndLearning](lean/Knowledge/CrossDomain/ObservabilityAndLearning.lean)

- `Knowledge.CrossDomain.ObservabilityAndLearning.LatentChange` — definition_or_model
- `Knowledge.CrossDomain.ObservabilityAndLearning.OutputChange` — definition_or_model
- `Knowledge.CrossDomain.ObservabilityAndLearning.BehavioralEquivalent` — definition_or_model
- `Knowledge.CrossDomain.ObservabilityAndLearning.ReadFactors` — definition_or_model
- `Knowledge.CrossDomain.ObservabilityAndLearning.output_change_requires_latent_change` — proof_draft
- `Knowledge.CrossDomain.ObservabilityAndLearning.equivalence_excludes_output_change` — proof_draft
- `Knowledge.CrossDomain.ObservabilityAndLearning.latent_change_no_output_counterexample` — proof_draft
- `Knowledge.CrossDomain.ObservabilityAndLearning.RetrievalBottleneckHypothesis` — open_proposition
- `Knowledge.CrossDomain.ObservabilityAndLearning.DiagnosticProbeTarget` — open_proposition

### [Knowledge.Emergence.CoarseGraining](lean/Knowledge/Emergence/CoarseGraining.lean)

- `Knowledge.Emergence.CoarseGraining.ClosedMacro` — definition_or_model
- `Knowledge.Emergence.CoarseGraining.DegenerateCode` — definition_or_model
- `Knowledge.Emergence.CoarseGraining.MacroPredictable` — definition_or_model
- `Knowledge.Emergence.CoarseGraining.MacroSensitive` — definition_or_model
- `Knowledge.Emergence.CoarseGraining.closure_predictable` — proof_draft
- `Knowledge.Emergence.CoarseGraining.macro_aliasing_no_closure` — proof_draft
- `Knowledge.Emergence.CoarseGraining.degenerate_not_injective` — proof_draft
- `Knowledge.Emergence.CoarseGraining.macro_compose` — proof_draft
- `Knowledge.Emergence.CoarseGraining.CausalEmergenceTarget` — open_proposition

### [Knowledge.Emergence.CollectiveDynamics](lean/Knowledge/Emergence/CollectiveDynamics.lean)

- `Knowledge.Emergence.CollectiveDynamics.branchingMean` — definition_or_model
- `Knowledge.Emergence.CollectiveDynamics.Subcritical` — definition_or_model
- `Knowledge.Emergence.CollectiveDynamics.Critical` — definition_or_model
- `Knowledge.Emergence.CollectiveDynamics.Supercritical` — definition_or_model
- `Knowledge.Emergence.CollectiveDynamics.branching_step` — proof_draft
- `Knowledge.Emergence.CollectiveDynamics.critical_constant` — proof_draft
- `Knowledge.Emergence.CollectiveDynamics.branching_nonnegative` — proof_draft
- `Knowledge.Emergence.CollectiveDynamics.subcritical_nonincrease` — proof_draft
- `Knowledge.Emergence.CollectiveDynamics.supercritical_increase` — proof_draft
- `Knowledge.Emergence.CollectiveDynamics.CriticalityBenefitHypothesis` — open_proposition

### [Knowledge.Foundations.Composition](lean/Knowledge/Foundations/Composition.lean)

- `Knowledge.Foundations.Composition.Commutes` — definition_or_model
- `Knowledge.Foundations.Composition.iterate` — definition_or_model
- `Knowledge.Foundations.Composition.Refines` — definition_or_model
- `Knowledge.Foundations.Composition.productStep` — definition_or_model
- `Knowledge.Foundations.Composition.FiberInvariant` — definition_or_model
- `Knowledge.Foundations.Composition.identity_commutes` — proof_draft
- `Knowledge.Foundations.Composition.commutes_comp` — proof_draft
- `Knowledge.Foundations.Composition.commutes_iterate` — proof_draft
- `Knowledge.Foundations.Composition.product_projection` — proof_draft
- `Knowledge.Foundations.Composition.product_projection_right` — proof_draft
- `Knowledge.Foundations.Composition.abstraction_collision_preserved` — proof_draft
- `Knowledge.Foundations.Composition.ApproximateRefinementTarget` — open_proposition

### [Knowledge.Foundations.Interventions](lean/Knowledge/Foundations/Interventions.lean)

- `Knowledge.Foundations.Interventions.Experiment` — definition_or_model
- `Knowledge.Foundations.Interventions.outcome` — definition_or_model
- `Knowledge.Foundations.Interventions.contrast` — definition_or_model
- `Knowledge.Foundations.Interventions.NullEffect` — definition_or_model
- `Knowledge.Foundations.Interventions.StateMatched` — definition_or_model
- `Knowledge.Foundations.Interventions.InterventionsCommute` — definition_or_model
- `Knowledge.Foundations.Interventions.Mediates` — definition_or_model
- `Knowledge.Foundations.Interventions.contrast_self` — proof_draft
- `Knowledge.Foundations.Interventions.contrast_antisymm` — proof_draft
- `Knowledge.Foundations.Interventions.contrast_chain` — proof_draft
- `Knowledge.Foundations.Interventions.null_iff_zero` — proof_draft
- `Knowledge.Foundations.Interventions.same_mediator_same_outcome` — proof_draft
- `Knowledge.Foundations.Interventions.CausalIdentificationProblem` — open_proposition

### [Knowledge.Intelligence.Compositionality](lean/Knowledge/Intelligence/Compositionality.lean)

- `Knowledge.Intelligence.Compositionality.Compositional` — definition_or_model
- `Knowledge.Intelligence.Compositionality.ContextInvariant` — definition_or_model
- `Knowledge.Intelligence.Compositionality.PreservesRelation` — definition_or_model
- `Knowledge.Intelligence.Compositionality.ReflectsRelation` — definition_or_model
- `Knowledge.Intelligence.Compositionality.composition_closed` — proof_draft
- `Knowledge.Intelligence.Compositionality.relation_composition` — proof_draft
- `Knowledge.Intelligence.Compositionality.reflect_equality_injective` — proof_draft
- `Knowledge.Intelligence.Compositionality.context_invariance_excludes_switch` — proof_draft
- `Knowledge.Intelligence.Compositionality.SystematicRecombinationTarget` — open_proposition

### [Knowledge.Intelligence.EmbodiedAgency](lean/Knowledge/Intelligence/EmbodiedAgency.lean)

- `Knowledge.Intelligence.EmbodiedAgency.Agent` — definition_or_model
- `Knowledge.Intelligence.EmbodiedAgency.closedStep` — definition_or_model
- `Knowledge.Intelligence.EmbodiedAgency.GoalPolicy` — definition_or_model
- `Knowledge.Intelligence.EmbodiedAgency.ActionSensitive` — definition_or_model
- `Knowledge.Intelligence.EmbodiedAgency.RequiredAction` — definition_or_model
- `Knowledge.Intelligence.EmbodiedAgency.same_observation_same_action` — proof_draft
- `Knowledge.Intelligence.EmbodiedAgency.ambiguity_blocks_policy` — proof_draft
- `Knowledge.Intelligence.EmbodiedAgency.insensitive_action` — proof_draft
- `Knowledge.Intelligence.EmbodiedAgency.ClosedLoopAdaptationTarget` — open_proposition

### [Knowledge.Intelligence.Uncertainty](lean/Knowledge/Intelligence/Uncertainty.lean)

- `Knowledge.Intelligence.Uncertainty.compatible` — definition_or_model
- `Knowledge.Intelligence.Uncertainty.Certain` — definition_or_model
- `Knowledge.Intelligence.Uncertainty.Ambiguous` — definition_or_model
- `Knowledge.Intelligence.Uncertainty.SoundAnswer` — definition_or_model
- `Knowledge.Intelligence.Uncertainty.certainty_unique` — proof_draft
- `Knowledge.Intelligence.Uncertainty.sound_answer_on_collision` — proof_draft
- `Knowledge.Intelligence.Uncertainty.abstain_sound` — proof_draft
- `Knowledge.Intelligence.Uncertainty.NontrivialSoundPolicyTarget` — open_proposition

### [Knowledge.Mathematics.FiniteProbability](lean/Knowledge/Mathematics/FiniteProbability.lean)

- `Knowledge.Mathematics.FiniteProbability.Normalized` — definition_or_model
- `Knowledge.Mathematics.FiniteProbability.expectation` — definition_or_model
- `Knowledge.Mathematics.FiniteProbability.variance` — definition_or_model
- `Knowledge.Mathematics.FiniteProbability.SameMoments` — definition_or_model
- `Knowledge.Mathematics.FiniteProbability.expectation_constant` — proof_draft
- `Knowledge.Mathematics.FiniteProbability.expectation_add` — proof_draft
- `Knowledge.Mathematics.FiniteProbability.expectation_mono` — proof_draft
- `Knowledge.Mathematics.FiniteProbability.variance_nonnegative` — proof_draft
- `Knowledge.Mathematics.FiniteProbability.expectation_bounded` — proof_draft

### [Knowledge.Mathematics.InformationBottlenecks](lean/Knowledge/Mathematics/InformationBottlenecks.lean)

- `Knowledge.Mathematics.InformationBottlenecks.SufficientFor` — definition_or_model
- `Knowledge.Mathematics.InformationBottlenecks.Decodes` — definition_or_model
- `Knowledge.Mathematics.InformationBottlenecks.Coarser` — definition_or_model
- `Knowledge.Mathematics.InformationBottlenecks.JointCode` — definition_or_model
- `Knowledge.Mathematics.InformationBottlenecks.TaskFamilySufficiency` — definition_or_model
- `Knowledge.Mathematics.InformationBottlenecks.decoder_sufficient` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.sufficiency_refinement` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.joint_code_left` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.joint_code_right` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.identity_sufficient` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.family_subset` — proof_draft
- `Knowledge.Mathematics.InformationBottlenecks.MinimalSufficientCodeTarget` — open_proposition

### [Knowledge.Mathematics.LinearSystems](lean/Knowledge/Mathematics/LinearSystems.lean)

- `Knowledge.Mathematics.LinearSystems.superpose` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.NullDirection` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.Observable` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.impulse` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.gainStep` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.twoStep` — definition_or_model
- `Knowledge.Mathematics.LinearSystems.two_step_expansion` — proof_draft
- `Knowledge.Mathematics.LinearSystems.zero_input_gain` — proof_draft
- `Knowledge.Mathematics.LinearSystems.zero_coupling_ignores_input` — proof_draft
- `Knowledge.Mathematics.LinearSystems.linear_null_direction` — proof_draft
- `Knowledge.Mathematics.LinearSystems.null_direction_not_injective` — proof_draft
- `Knowledge.Mathematics.LinearSystems.additive_composition` — proof_draft
- `Knowledge.Mathematics.LinearSystems.ObservabilityHorizonTarget` — open_proposition

### [Knowledge.Mathematics.PerturbedDynamics](lean/Knowledge/Mathematics/PerturbedDynamics.lean)

- `Knowledge.Mathematics.PerturbedDynamics.errorEnvelope` — definition_or_model
- `Knowledge.Mathematics.PerturbedDynamics.ErrorRecurrence` — definition_or_model
- `Knowledge.Mathematics.PerturbedDynamics.UniformBound` — definition_or_model
- `Knowledge.Mathematics.PerturbedDynamics.boundedNoise` — definition_or_model
- `Knowledge.Mathematics.PerturbedDynamics.envelope_bound` — proof_draft
- `Knowledge.Mathematics.PerturbedDynamics.invariant_error_bound` — proof_draft
- `Knowledge.Mathematics.PerturbedDynamics.stationary_error_radius` — proof_draft
- `Knowledge.Mathematics.PerturbedDynamics.perturbation_triangle` — proof_draft
- `Knowledge.Mathematics.PerturbedDynamics.affine_lipschitz` — proof_draft
- `Knowledge.Mathematics.PerturbedDynamics.InputToStateStabilityTarget` — open_proposition

### [Knowledge.Mathematics.Statistics](lean/Knowledge/Mathematics/Statistics.lean)

- `Knowledge.Mathematics.Statistics.total` — definition_or_model
- `Knowledge.Mathematics.Statistics.pairedEffect` — definition_or_model
- `Knowledge.Mathematics.Statistics.interaction` — definition_or_model
- `Knowledge.Mathematics.Statistics.AdditiveFactorial` — definition_or_model
- `Knowledge.Mathematics.Statistics.SampleBounded` — definition_or_model
- `Knowledge.Mathematics.Statistics.paired_self` — proof_draft
- `Knowledge.Mathematics.Statistics.paired_difference` — proof_draft
- `Knowledge.Mathematics.Statistics.paired_nonneg` — proof_draft
- `Knowledge.Mathematics.Statistics.additive_zero_interaction` — proof_draft
- `Knowledge.Mathematics.Statistics.interaction_swap` — proof_draft
- `Knowledge.Mathematics.Statistics.IndependentSeedsHypothesis` — open_proposition
- `Knowledge.Mathematics.Statistics.ReplicationTarget` — open_proposition

### [Knowledge.Neurobiology.CircuitMotifs](lean/Knowledge/Neurobiology/CircuitMotifs.lean)

- `Knowledge.Neurobiology.CircuitMotifs.feedforward` — definition_or_model
- `Knowledge.Neurobiology.CircuitMotifs.disinhibit` — definition_or_model
- `Knowledge.Neurobiology.CircuitMotifs.coincidence` — definition_or_model
- `Knowledge.Neurobiology.CircuitMotifs.divisiveGain` — definition_or_model
- `Knowledge.Neurobiology.CircuitMotifs.bilateral` — definition_or_model
- `Knowledge.Neurobiology.CircuitMotifs.matched_feedforward_zero` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.disinhibition_upper` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.complete_disinhibition` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.joint_threshold` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.bilateral_difference` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.divisive_gain_le` — proof_draft
- `Knowledge.Neurobiology.CircuitMotifs.ContextGatedCircuitTarget` — open_proposition

### [Knowledge.Neurobiology.Conductance](lean/Knowledge/Neurobiology/Conductance.lean)

- `Knowledge.Neurobiology.Conductance.current` — definition_or_model
- `Knowledge.Neurobiology.Conductance.totalCurrent` — definition_or_model
- `Knowledge.Neurobiology.Conductance.equilibrium` — definition_or_model
- `Knowledge.Neurobiology.Conductance.membraneStep` — definition_or_model
- `Knowledge.Neurobiology.Conductance.reversal_zero` — proof_draft
- `Knowledge.Neurobiology.Conductance.positive_drive` — proof_draft
- `Knowledge.Neurobiology.Conductance.negative_drive` — proof_draft
- `Knowledge.Neurobiology.Conductance.total_expansion` — proof_draft
- `Knowledge.Neurobiology.Conductance.equilibrium_zero` — proof_draft
- `Knowledge.Neurobiology.Conductance.membrane_difference` — proof_draft
- `Knowledge.Neurobiology.Conductance.ShuntingSelectivityHypothesis` — open_proposition

### [Knowledge.Neurobiology.Metaplasticity](lean/Knowledge/Neurobiology/Metaplasticity.lean)

- `Knowledge.Neurobiology.Metaplasticity.thresholdStep` — definition_or_model
- `Knowledge.Neurobiology.Metaplasticity.bcmPressure` — definition_or_model
- `Knowledge.Neurobiology.Metaplasticity.modulatedRate` — definition_or_model
- `Knowledge.Neurobiology.Metaplasticity.weightStep` — definition_or_model
- `Knowledge.Neurobiology.Metaplasticity.threshold_constant` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.threshold_difference` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.bcm_above_positive` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.bcm_below_negative` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.threshold_higher_less_pressure` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.modulation_freeze` — proof_draft
- `Knowledge.Neurobiology.Metaplasticity.ActivityDependentThresholdBenefitHypothesis` — open_proposition

### [Knowledge.Neurobiology.ReplayDynamics](lean/Knowledge/Neurobiology/ReplayDynamics.lean)

- `Knowledge.Neurobiology.ReplayDynamics.replayStep` — definition_or_model
- `Knowledge.Neurobiology.ReplayDynamics.replayRequired` — definition_or_model
- `Knowledge.Neurobiology.ReplayDynamics.gatedReplay` — definition_or_model
- `Knowledge.Neurobiology.ReplayDynamics.ReplaySchedule` — definition_or_model
- `Knowledge.Neurobiology.ReplayDynamics.no_replay_decay` — proof_draft
- `Knowledge.Neurobiology.ReplayDynamics.closed_gate_decay` — proof_draft
- `Knowledge.Neurobiology.ReplayDynamics.replay_target` — proof_draft
- `Knowledge.Neurobiology.ReplayDynamics.replay_prevents_decay` — proof_draft
- `Knowledge.Neurobiology.ReplayDynamics.replay_excess` — proof_draft
- `Knowledge.Neurobiology.ReplayDynamics.EndogenousReplayTarget` — open_proposition
- `Knowledge.Neurobiology.ReplayDynamics.ReplaySelectivityProblem` — open_proposition

### [Knowledge.Neurobiology.ShortTermPlasticity](lean/Knowledge/Neurobiology/ShortTermPlasticity.lean)

- `Knowledge.Neurobiology.ShortTermPlasticity.release` — definition_or_model
- `Knowledge.Neurobiology.ShortTermPlasticity.deplete` — definition_or_model
- `Knowledge.Neurobiology.ShortTermPlasticity.recover` — definition_or_model
- `Knowledge.Neurobiology.ShortTermPlasticity.pulse` — definition_or_model
- `Knowledge.Neurobiology.ShortTermPlasticity.facilitate` — definition_or_model
- `Knowledge.Neurobiology.ShortTermPlasticity.release_conservation` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.release_nonnegative` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.depletion_nonnegative` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.depletion_le` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.recovery_increases` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.recovery_full` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.pulse_affine` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.pulse_fixed` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.facilitation_bounds` — proof_draft
- `Knowledge.Neurobiology.ShortTermPlasticity.FrequencyDependentTransmissionHypothesis` — open_proposition

### [Knowledge.Neurobiology.SpikeCoding](lean/Knowledge/Neurobiology/SpikeCoding.lean)

- `Knowledge.Neurobiology.SpikeCoding.spikeCount` — definition_or_model
- `Knowledge.Neurobiology.SpikeCoding.timedTrace` — definition_or_model
- `Knowledge.Neurobiology.SpikeCoding.rateEquivalent` — definition_or_model
- `Knowledge.Neurobiology.SpikeCoding.timingSensitive` — definition_or_model
- `Knowledge.Neurobiology.SpikeCoding.count_append` — proof_draft
- `Knowledge.Neurobiology.SpikeCoding.same_count_examples` — proof_draft
- `Knowledge.Neurobiology.SpikeCoding.early_spike` — proof_draft
- `Knowledge.Neurobiology.SpikeCoding.late_spike` — proof_draft
- `Knowledge.Neurobiology.SpikeCoding.timing_matters` — proof_draft
- `Knowledge.Neurobiology.SpikeCoding.count_only_cannot_be_timing_sensitive` — proof_draft

### [Knowledge.Neurobiology.StructuralPlasticity](lean/Knowledge/Neurobiology/StructuralPlasticity.lean)

- `Knowledge.Neurobiology.StructuralPlasticity.grow` — definition_or_model
- `Knowledge.Neurobiology.StructuralPlasticity.prune` — definition_or_model
- `Knowledge.Neurobiology.StructuralPlasticity.Budgeted` — definition_or_model
- `Knowledge.Neurobiology.StructuralPlasticity.canGrow` — definition_or_model
- `Knowledge.Neurobiology.StructuralPlasticity.PersistentEdge` — definition_or_model
- `Knowledge.Neurobiology.StructuralPlasticity.growth_retains` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.prune_removes` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.pruning_subset` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.pruning_budget` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.growth_existing` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.growth_new_card` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.growth_budget` — proof_draft
- `Knowledge.Neurobiology.StructuralPlasticity.StructuralSelectionProblem` — open_proposition

### [Knowledge.OpenProblems.NextQuestions](lean/Knowledge/OpenProblems/NextQuestions.lean)

- `Knowledge.OpenProblems.NextQuestions.QuantizedLongTermRetentionProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.EmergentCompartmentProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.NativePredictiveModelProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.CausalSufficiencyOfPlasticityProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.RobustMemoryWithoutReplayProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.AdaptiveResourceAllocationProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.EndogenousCreditProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.LearningUnderDistributionShiftProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.ConsciousnessProxySpecificityProblem` — open_proposition
- `Knowledge.OpenProblems.NextQuestions.CounterfactualSelfModelProblem` — open_proposition



# Neue Fachmodule v0.3

- [`Knowledge.Foundations.Histories`](lean/Knowledge/Foundations/Histories.lean) — Causal histories, observational equivalence and extensions (MATHLIB, NERVA-FRAME)
- [`Knowledge.Foundations.Symmetries`](lean/Knowledge/Foundations/Symmetries.lean) — Equivariance, invariant initial states and symmetry breaking (MATHLIB, NERVA-FRAME)
- [`Knowledge.Mathematics.MarkovDynamics`](lean/Knowledge/Mathematics/MarkovDynamics.lean) — Finite stochastic kernels and distribution preservation (MATHLIB, FADING)
- [`Knowledge.Mathematics.FiniteInformationBounds`](lean/Knowledge/Mathematics/FiniteInformationBounds.lean) — Finite coding, collision and compression limits (MATHLIB, SHANNON, BOTTLENECK)
- [`Knowledge.Mathematics.EntropyAndDivergence`](lean/Knowledge/Mathematics/EntropyAndDivergence.lean) — Entropy and information identities with explicit domains (MATHLIB, SHANNON, BOTTLENECK)
- [`Knowledge.Mathematics.BistableDynamics`](lean/Knowledge/Mathematics/BistableDynamics.lean) — Double-well potentials and elementary bistability (MATHLIB, HOPFIELD, BENNA)
- [`Knowledge.Mathematics.TimescaleSeparation`](lean/Knowledge/Mathematics/TimescaleSeparation.lean) — Coupled relaxation and conserved weighted memory (MATHLIB, BENNA, CLS)
- [`Knowledge.Mathematics.LinearObservability`](lean/Knowledge/Mathematics/LinearObservability.lean) — Observation kernels and invisible linear directions (MATHLIB, NERVA-FRAME)
- [`Knowledge.Mathematics.SignalNoise`](lean/Knowledge/Mathematics/SignalNoise.lean) — Signal margins, perturbation and discriminability (MATHLIB, SHANNON)
- [`Knowledge.ComputerScience.ResourceBounds`](lean/Knowledge/ComputerScience/ResourceBounds.lean) — Time, memory and event resource accounting (MATHLIB, NERVA-FRAME)
- [`Knowledge.ComputerScience.Refinement`](lean/Knowledge/ComputerScience/Refinement.lean) — Simulation relations and implementation abstraction (MATHLIB, NERVA-CORE)
- [`Knowledge.ComputerScience.CheckpointSemantics`](lean/Knowledge/ComputerScience/CheckpointSemantics.lean) — Exact replay, hidden state and fork isolation (MATHLIB, NERVA-CORE, NERVA-DEFERRED)
- [`Knowledge.ComputerScience.Asynchrony`](lean/Knowledge/ComputerScience/Asynchrony.lean) — Commuting local events and schedule sensitivity (MATHLIB, NERVA-CORE)
- [`Knowledge.ArtificialIntelligence.Identifiability`](lean/Knowledge/ArtificialIntelligence/Identifiability.lean) — Observational ambiguity, competing predictors and discriminating data (MATHLIB, CHOLLET, NERVA-FRAME)
- [`Knowledge.ArtificialIntelligence.ContrastiveStructure`](lean/Knowledge/ArtificialIntelligence/ContrastiveStructure.lean) — Pairwise objectives and collapse without separation (MATHLIB, CHOLLET, INFOMORPHIC)
- [`Knowledge.ArtificialIntelligence.OnlineRegret`](lean/Knowledge/ArtificialIntelligence/OnlineRegret.lean) — Cumulative performance and comparator-dependent regret (MATHLIB, PLASTICITY)
- [`Knowledge.ArtificialIntelligence.MemoryInterference`](lean/Knowledge/ArtificialIntelligence/MemoryInterference.lean) — Readout interference, overlap and protection margins (MATHLIB, BENNA, NERVA-COUPLING)
- [`Knowledge.ArtificialIntelligence.SequencePrediction`](lean/Knowledge/ArtificialIntelligence/SequencePrediction.lean) — History ambiguity and irreducible point prediction error (MATHLIB, NERVA-FRAME)
- [`Knowledge.Neurobiology.SynapticTagging`](lean/Knowledge/Neurobiology/SynapticTagging.lean) — Local tag decay and shared consolidation resource abstraction (MATHLIB, TAGGING, BENNA)
- [`Knowledge.Neurobiology.DendriticGating`](lean/Knowledge/Neurobiology/DendriticGating.lean) — Multiplicative local context and compartment gating (MATHLIB, DENDRITES, INFOMORPHIC)
- [`Knowledge.Neurobiology.AdaptiveThresholds`](lean/Knowledge/Neurobiology/AdaptiveThresholds.lean) — Activity-dependent threshold adaptation and fixed points (MATHLIB, ZENKE, NERVA-CORE)
- [`Knowledge.Neurobiology.NeuromodulatoryFields`](lean/Knowledge/Neurobiology/NeuromodulatoryFields.lean) — Endogenous three-factor plasticity and local modulation (MATHLIB, ELIGIBILITY, NERVA-CORE)
- [`Knowledge.Neurobiology.ExcitatoryInhibitoryBalance`](lean/Knowledge/Neurobiology/ExcitatoryInhibitoryBalance.lean) — Signed currents, cancellation and balanced activity limits (MATHLIB, INHIBITION, ZENKE)
- [`Knowledge.Neurobiology.AxonalDelays`](lean/Knowledge/Neurobiology/AxonalDelays.lean) — Causal delays and coincidence windows (MATHLIB, STDP, NERVA-CORE)
- [`Knowledge.Neurobiology.DevelopmentalPruning`](lean/Knowledge/Neurobiology/DevelopmentalPruning.lean) — Developmental growth and pruning hysteresis (MATHLIB, CONNECTOME, NERVA-DEFERRED)
- [`Knowledge.Neurobiology.IntrinsicExcitability`](lean/Knowledge/Neurobiology/IntrinsicExcitability.lean) — Excitability as a local allocation bias, not a memory label (MATHLIB, ENGRAM, ZENKE)
- [`Knowledge.Neurobiology.SynapticCompetition`](lean/Knowledge/Neurobiology/SynapticCompetition.lean) — Fixed-resource competition and normalization tradeoffs (MATHLIB, NERVA-CORE, ZENKE)
- [`Knowledge.Intelligence.ActiveSensing`](lean/Knowledge/Intelligence/ActiveSensing.lean) — Action-dependent observability and information-seeking behavior (MATHLIB, LEGG, CHOLLET)
- [`Knowledge.Intelligence.TransferAndAbstraction`](lean/Knowledge/Intelligence/TransferAndAbstraction.lean) — Invariance, task transfer and abstraction sufficiency (MATHLIB, CHOLLET)
- [`Knowledge.Intelligence.CounterfactualPlanning`](lean/Knowledge/Intelligence/CounterfactualPlanning.lean) — Model errors, robust action preference and counterfactual distinction (MATHLIB, LEGG)
- [`Knowledge.Intelligence.SelfMonitoring`](lean/Knowledge/Intelligence/SelfMonitoring.lean) — Calibration, internal error estimates and proxy limitations (MATHLIB, CHOLLET, HOT)
- [`Knowledge.Consciousness.PerturbationalStructure`](lean/Knowledge/Consciousness/PerturbationalStructure.lean) — Operational response differentiation under perturbation (MATHLIB, PCI, COGITATE)
- [`Knowledge.Consciousness.InformationAccessLimits`](lean/Knowledge/Consciousness/InformationAccessLimits.lean) — Access channels, broadcast collisions and task availability (MATHLIB, GNWT, AI-CONSCIOUSNESS)
- [`Knowledge.Consciousness.IntegrationAcrossCuts`](lean/Knowledge/Consciousness/IntegrationAcrossCuts.lean) — Counterfactual dependence across a bipartition (MATHLIB, IIT, CAUSALMACRO)
- [`Knowledge.Consciousness.SelfModelSemantics`](lean/Knowledge/Consciousness/SelfModelSemantics.lean) — Internal self-observation and limits of introspection (MATHLIB, HOT, AI-CONSCIOUSNESS)
- [`Knowledge.Emergence.OrderParameters`](lean/Knowledge/Emergence/OrderParameters.lean) — Macroscopic measurements, invariance and hidden microstate differences (MATHLIB, CAUSALMACRO, AVALANCHES)
- [`Knowledge.Emergence.CollectiveThresholds`](lean/Knowledge/Emergence/CollectiveThresholds.lean) — Cooperative threshold activation and nonlinear superposition (MATHLIB, DENDRITES, AVALANCHES)
- [`Knowledge.Emergence.RedundancyAndRobustness`](lean/Knowledge/Emergence/RedundancyAndRobustness.lean) — Functional degeneracy and single-component failure tolerance (MATHLIB, DEGENERACY)
- [`Knowledge.CrossDomain.LocalSufficiency`](lean/Knowledge/CrossDomain/LocalSufficiency.lean) — Local information enrichment and minimal impossibility bridges (MATHLIB, NERVA-COUPLING, INFOMORPHIC)
- [`Knowledge.CrossDomain.RetentionPlasticityBounds`](lean/Knowledge/CrossDomain/RetentionPlasticityBounds.lean) — Finite retention budgets and cumulative interference bounds (MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY)
- [`Knowledge.CrossDomain.NativeReadout`](lean/Knowledge/CrossDomain/NativeReadout.lean) — Separation of stored information from native behavioral access (MATHLIB, NERVA-DEFERRED, NERVA-FRAME)
- [`Knowledge.CrossDomain.CausalFactorialDesign`](lean/Knowledge/CrossDomain/CausalFactorialDesign.lean) — Paired two-factor intervention contrasts and ambiguity (MATHLIB, NERVA-DEFERRED, EFFECTOME)
- [`Knowledge.CrossDomain.StructuralEffectiveMismatch`](lean/Knowledge/CrossDomain/StructuralEffectiveMismatch.lean) — Distinguishing anatomical reachability from actual functional influence (MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED)
- [`Knowledge.Counterexamples.InformationAndDynamics`](lean/Knowledge/Counterexamples/InformationAndDynamics.lean) — Explicit countermodels for overstrong interdisciplinary claims (MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS)
- [`Knowledge.Counterexamples.ProxyFailures`](lean/Knowledge/Counterexamples/ProxyFailures.lean) — Boundedness, synchrony and causal dependence do not imply learning (MATHLIB, NERVA-FRAME, COGITATE)
- [`Knowledge.OpenProblems.IntegratedResearch`](lean/Knowledge/OpenProblems/IntegratedResearch.lean) — Unasserted propositions linking learning, structure and access (MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED)

## Neue Deklarationen v0.3

| Lean-Name | Typ | Status | Quellen |
|---|---|---|---|
| `Knowledge.Foundations.Histories.evolve` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.historyReadout` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.FutureEquivalent` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.HistoryCollision` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.evolve_append` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.future_equiv_refl` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.future_equiv_trans` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.future_equiv_step` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.collision_irreversible` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Histories.SufficientHistoryRepresentationTarget` | def | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.Equivariant` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.FixedBy` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.InvariantReadout` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.iterate` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.fixed_preserved` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.fixed_orbit` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.equivariant_comp` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.invariant_identifies_orbit` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.SpontaneousSymmetryBreakingTarget` | def | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.Foundations.Symmetries.no_deterministic_break` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.MarkovDynamics.Distribution` | def | definition_or_model | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.Stochastic` | def | definition_or_model | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.push` | def | definition_or_model | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.Stationary` | def | definition_or_model | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.Absorbing` | def | definition_or_model | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.push_nonneg` | theorem | proof_draft | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.push_mass` | theorem | proof_draft | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.push_distribution` | theorem | proof_draft | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.MixingTarget` | def | open_proposition | MATHLIB, FADING |
| `Knowledge.Mathematics.MarkovDynamics.MetastabilityTarget` | def | open_proposition | MATHLIB, FADING |
| `Knowledge.Mathematics.FiniteInformationBounds.Lossless` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.FiberConstant` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.LosslessFor` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.lossless_injective` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.lossless_card` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.insufficient_capacity` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.task_sufficient_fiber` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.compression_composes` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.FiniteInformationBounds.TaskPreservingCompressionTarget` | def | open_proposition | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.entropyTerm` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.entropy` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.klTerm` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.divergence` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.SupportedOn` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.mutualFromEntropies` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.conditionalFromEntropies` | def | definition_or_model | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.entropy_zero` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.entropy_one` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.entropy_term_nonneg` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.divergence_self` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.chain_identity` | theorem | proof_draft | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.EntropyAndDivergence.DataProcessingTarget` | def | open_proposition | MATHLIB, SHANNON, BOTTLENECK |
| `Knowledge.Mathematics.BistableDynamics.potential` | def | definition_or_model | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.drift` | def | definition_or_model | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.step` | def | definition_or_model | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.Fixed` | def | definition_or_model | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.BasinInvariant` | def | definition_or_model | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.potential_nonnegative` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.minima` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.fixed_positive` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.fixed_negative` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.fixed_zero` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.odd_step` | theorem | proof_draft | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.BistableDynamics.RobustBistabilityTarget` | def | open_proposition | MATHLIB, HOPFIELD, BENNA |
| `Knowledge.Mathematics.TimescaleSeparation.fastStep` | def | definition_or_model | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.slowStep` | def | definition_or_model | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.weightedTrace` | def | definition_or_model | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.difference` | def | definition_or_model | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.difference_multiplier` | theorem | proof_draft | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.conserved_trace` | theorem | proof_draft | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.fixed_diagonal` | theorem | proof_draft | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.fast_convex` | theorem | proof_draft | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.contract_difference` | theorem | proof_draft | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.TimescaleSeparation.DurableUnderDriveTarget` | def | open_proposition | MATHLIB, BENNA, CLS |
| `Knowledge.Mathematics.LinearObservability.Invisible` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.Distinguishable` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.orbit` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.Unobservable` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.invisible_shift` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.invisible_add` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.invisible_scale` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.orbit_add` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.unobservable_shift` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.LinearObservability.FullObservabilityTarget` | def | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.Mathematics.SignalNoise.margin` | def | definition_or_model | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.BoundedError` | def | definition_or_model | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.RobustThreshold` | def | definition_or_model | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.SignalToNoise` | def | definition_or_model | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.margin_error` | theorem | proof_draft | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.threshold_robust` | theorem | proof_draft | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.distinct_under_noise` | theorem | proof_draft | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.snr_scale` | theorem | proof_draft | MATHLIB, SHANNON |
| `Knowledge.Mathematics.SignalNoise.RobustDecodingTarget` | def | open_proposition | MATHLIB, SHANNON |
| `Knowledge.ComputerScience.ResourceBounds.Cost` | structure | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.serial` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.parallel` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.Within` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.serial_work` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.parallel_memory_ge` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.parallel_latency_le` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.within_trans` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.SparseEventBudget` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.ResourceBounds.ResourceMatchedComparisonTarget` | def | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.ComputerScience.Refinement.Refines` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.run` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.Invariant` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.refinement_run` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.refinement_composes` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.invariant_pullback` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.NativeOutputAgreement` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.output_refinement` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Refinement.NumericalRefinementTarget` | def | open_proposition | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.CheckpointSemantics.Replay` | def | definition_or_model | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.CompleteCheckpoint` | def | definition_or_model | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.ReplayEquivalent` | def | definition_or_model | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.Fork` | def | definition_or_model | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.updateLeft` | def | definition_or_model | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.restore_exact` | theorem | proof_draft | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.fork_right_unchanged` | theorem | proof_draft | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.incomplete_checkpoint_collision` | theorem | proof_draft | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.replay_step_equiv` | theorem | proof_draft | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.CheckpointSemantics.ObservationalCheckpointTarget` | def | open_proposition | MATHLIB, NERVA-CORE, NERVA-DEFERRED |
| `Knowledge.ComputerScience.Asynchrony.Commutes` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.execute` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.IndependentPair` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.ScheduleSensitive` | def | definition_or_model | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.commute_symm` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.adjacent_swap` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.independence_no_sensitivity` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.disjoint_pair_updates` | theorem | proof_draft | MATHLIB, NERVA-CORE |
| `Knowledge.ComputerScience.Asynchrony.ScheduleInvariantTarget` | def | open_proposition | MATHLIB, NERVA-CORE |
| `Knowledge.ArtificialIntelligence.Identifiability.Fits` | def | definition_or_model | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.AgreeOn` | def | definition_or_model | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.Identified` | def | definition_or_model | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.fits_empty` | theorem | proof_draft | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.fits_cons` | theorem | proof_draft | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.conflicting_labels` | theorem | proof_draft | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.ambiguity_blocks_identification` | theorem | proof_draft | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.DiscriminatingExperiment` | def | definition_or_model | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.Identifiability.UnsupervisedIdentifiabilityTarget` | def | open_proposition | MATHLIB, CHOLLET, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.PairAgreement` | def | definition_or_model | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.PairSeparation` | def | definition_or_model | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.Collapsed` | def | definition_or_model | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.SquaredAlignment` | def | definition_or_model | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.constant_alignment` | theorem | proof_draft | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.collapse_fails_negative` | theorem | proof_draft | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.inconsistent_pairs` | theorem | proof_draft | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.alignment_nonneg` | theorem | proof_draft | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.ContrastiveStructure.EndogenousPairSelectionTarget` | def | open_proposition | MATHLIB, CHOLLET, INFOMORPHIC |
| `Knowledge.ArtificialIntelligence.OnlineRegret.cumulative` | def | definition_or_model | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.regret` | def | definition_or_model | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.averageRegret` | def | definition_or_model | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.regret_zero` | theorem | proof_draft | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.regret_succ` | theorem | proof_draft | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.regret_chain` | theorem | proof_draft | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.dominated_regret` | theorem | proof_draft | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.SublinearRegretTarget` | def | open_proposition | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.OnlineRegret.ComparatorFairnessTarget` | def | open_proposition | MATHLIB, PLASTICITY |
| `Knowledge.ArtificialIntelligence.MemoryInterference.read` | def | definition_or_model | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.update` | def | definition_or_model | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.Orthogonal` | def | definition_or_model | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.Interference` | def | definition_or_model | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.read_add` | theorem | proof_draft | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.interference_update` | theorem | proof_draft | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.orthogonal_protects` | theorem | proof_draft | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.simultaneous_preservation` | theorem | proof_draft | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.MemoryInterference.AutonomousOrthogonalUpdateTarget` | def | open_proposition | MATHLIB, BENNA, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.SequencePrediction.Error` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.UniformPrediction` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.Midpoint` | def | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.midpoint_equal_error` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.ambiguous_lower_bound` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.impossibility_uniform` | theorem | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.ArtificialIntelligence.SequencePrediction.UncertaintyRepresentationTarget` | def | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.Neurobiology.SynapticTagging.Synapse` | structure | definition_or_model | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.decayTag` | def | definition_or_model | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.capture` | def | definition_or_model | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.effective` | def | definition_or_model | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.untagged_no_capture` | theorem | proof_draft | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.no_resource_no_capture` | theorem | proof_draft | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.capture_gap` | theorem | proof_draft | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.tag_decay_preserves_weights` | theorem | proof_draft | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.SynapticTagging.TagSelectiveCaptureTarget` | def | open_proposition | MATHLIB, TAGGING, BENNA |
| `Knowledge.Neurobiology.DendriticGating.gate` | def | definition_or_model | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.compartment` | def | definition_or_model | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.twoBranch` | def | definition_or_model | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.localUpdate` | def | definition_or_model | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.closed_gate` | theorem | proof_draft | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.no_input_no_modulated_signal` | theorem | proof_draft | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.branch_isolation` | theorem | proof_draft | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.context_difference` | theorem | proof_draft | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.local_gate_blocks_update` | theorem | proof_draft | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.DendriticGating.ContextualCreditTarget` | def | open_proposition | MATHLIB, DENDRITES, INFOMORPHIC |
| `Knowledge.Neurobiology.AdaptiveThresholds.thresholdStep` | def | definition_or_model | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.rateStep` | def | definition_or_model | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.rateError` | def | definition_or_model | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.equilibrium_threshold` | theorem | proof_draft | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.above_target_raises` | theorem | proof_draft | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.below_target_lowers` | theorem | proof_draft | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.rate_error_decay` | theorem | proof_draft | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.no_adaptation_at_zero_rate` | theorem | proof_draft | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.AdaptiveThresholds.StableHomeostaticLoopTarget` | def | open_proposition | MATHLIB, ZENKE, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.threeFactor` | def | definition_or_model | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.fieldStep` | def | definition_or_model | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.Endogenous` | def | definition_or_model | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.localModulatedUpdate` | def | definition_or_model | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.eligibility_zero` | theorem | proof_draft | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.modulation_zero` | theorem | proof_draft | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.modulation_reversal` | theorem | proof_draft | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.local_equal_modulation` | theorem | proof_draft | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.field_difference` | theorem | proof_draft | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.NeuromodulatoryFields.TaskIndependentModulationTarget` | def | open_proposition | MATHLIB, ELIGIBILITY, NERVA-CORE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.netDrive` | def | definition_or_model | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.Balanced` | def | definition_or_model | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.inhibitoryStep` | def | definition_or_model | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.common_drive_cancels` | theorem | proof_draft | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.balanced_bounds` | theorem | proof_draft | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.inhibition_decreases_drive` | theorem | proof_draft | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.inhibitory_error_zero` | theorem | proof_draft | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.ExcitatoryInhibitoryBalance.BalancedSelectivityTarget` | def | open_proposition | MATHLIB, INHIBITION, ZENKE |
| `Knowledge.Neurobiology.AxonalDelays.arrival` | def | definition_or_model | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.Coincident` | def | definition_or_model | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.delayDifference` | def | definition_or_model | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.arrival_not_before` | theorem | proof_draft | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.common_delay_preserves` | theorem | proof_draft | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.exact_coincidence_zero` | theorem | proof_draft | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.longer_delay_changes_order` | theorem | proof_draft | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.delay_difference_shift` | theorem | proof_draft | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.AxonalDelays.LearnedTemporalAlignmentTarget` | def | open_proposition | MATHLIB, STDP, NERVA-CORE |
| `Knowledge.Neurobiology.DevelopmentalPruning.edgeStep` | def | definition_or_model | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.HysteresisBand` | def | definition_or_model | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.low_high_existing` | theorem | proof_draft | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.below_high_no_birth` | theorem | proof_draft | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.above_high_birth` | theorem | proof_draft | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.below_low_prune` | theorem | proof_draft | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.hysteresis_retains_history` | theorem | proof_draft | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.DevelopmentalPruning.TaskIndependentStructuralSelectionTarget` | def | open_proposition | MATHLIB, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Neurobiology.IntrinsicExcitability.score` | def | definition_or_model | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.recruited` | def | definition_or_model | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.excitabilityStep` | def | definition_or_model | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.increased_excitability_monotone` | theorem | proof_draft | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.equal_input_allocation` | theorem | proof_draft | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.allocation_threshold_gap` | theorem | proof_draft | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.no_drive_decay` | theorem | proof_draft | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.IntrinsicExcitability.DistinctEngramAllocationTarget` | def | open_proposition | MATHLIB, ENGRAM, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.budget` | def | definition_or_model | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.transfer` | def | definition_or_model | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.normalizedA` | def | definition_or_model | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.normalizedB` | def | definition_or_model | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.transfer_conserves` | theorem | proof_draft | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.transfer_cost` | theorem | proof_draft | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.normalization_budget` | theorem | proof_draft | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.zero_not_revived` | theorem | proof_draft | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.fixed_budget_no_joint_gain` | theorem | proof_draft | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Neurobiology.SynapticCompetition.ResourcePreservingAcquisitionTarget` | def | open_proposition | MATHLIB, NERVA-CORE, ZENKE |
| `Knowledge.Intelligence.ActiveSensing.ObservationallyEqual` | def | definition_or_model | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.SeparatingAction` | def | definition_or_model | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.PolicyReadout` | def | definition_or_model | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.equal_worlds_equal_response` | theorem | proof_draft | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.separation_refutes_equiv` | theorem | proof_draft | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.postprocess_cannot_separate` | theorem | proof_draft | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.ActiveSensing.ActiveDisambiguationTarget` | def | open_proposition | MATHLIB, LEGG, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.Sufficient` | def | definition_or_model | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.Invariant` | def | definition_or_model | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.Refines` | def | definition_or_model | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.transfer_refinement` | theorem | proof_draft | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.invariance_transfers` | theorem | proof_draft | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.wrong_invariance_blocks_transfer` | theorem | proof_draft | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.TransferAndAbstraction.MultiTaskRepresentationTarget` | def | open_proposition | MATHLIB, CHOLLET |
| `Knowledge.Intelligence.CounterfactualPlanning.Best` | def | definition_or_model | MATHLIB, LEGG |
| `Knowledge.Intelligence.CounterfactualPlanning.ApproxModel` | def | definition_or_model | MATHLIB, LEGG |
| `Knowledge.Intelligence.CounterfactualPlanning.RobustBest` | def | definition_or_model | MATHLIB, LEGG |
| `Knowledge.Intelligence.CounterfactualPlanning.robust_best_under_error` | theorem | proof_draft | MATHLIB, LEGG |
| `Knowledge.Intelligence.CounterfactualPlanning.zero_error_identical` | theorem | proof_draft | MATHLIB, LEGG |
| `Knowledge.Intelligence.CounterfactualPlanning.CounterfactualSensitivityTarget` | def | open_proposition | MATHLIB, LEGG |
| `Knowledge.Intelligence.SelfMonitoring.squaredError` | def | definition_or_model | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.Underestimates` | def | definition_or_model | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.ExactMonitor` | def | definition_or_model | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.squared_error_nonneg` | theorem | proof_draft | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.squared_error_zero` | theorem | proof_draft | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.monitor_collision` | theorem | proof_draft | MATHLIB, CHOLLET, HOT |
| `Knowledge.Intelligence.SelfMonitoring.CalibratedUncertaintyTarget` | def | open_proposition | MATHLIB, CHOLLET, HOT |
| `Knowledge.Consciousness.PerturbationalStructure.PerturbationResponse` | def | definition_or_model | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.DifferentialResponse` | def | definition_or_model | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.responseSet` | def | definition_or_model | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.responseCount` | def | definition_or_model | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.constant_no_difference` | theorem | proof_draft | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.postprocess_preserves_equality` | theorem | proof_draft | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.difference_requires_input_difference` | theorem | proof_draft | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.PerturbationalStructure.PerturbationComplexityTarget` | def | open_proposition | MATHLIB, PCI, COGITATE |
| `Knowledge.Consciousness.InformationAccessLimits.Broadcast` | def | definition_or_model | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.Accessible` | def | definition_or_model | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.JointAccess` | def | definition_or_model | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.broadcast_collision` | theorem | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.joint_access_left` | theorem | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.joint_access_right` | theorem | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.access_pair` | theorem | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InformationAccessLimits.EmergentBroadcastTarget` | def | open_proposition | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.IntegrationAcrossCuts.LeftIndependent` | def | definition_or_model | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.RightIndependent` | def | definition_or_model | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.Separable` | def | definition_or_model | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.CrossEffect` | def | definition_or_model | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.separable_left` | theorem | proof_draft | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.separable_right` | theorem | proof_draft | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.independent_separable` | theorem | proof_draft | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.cross_effect_nonseparable` | theorem | proof_draft | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.IntegrationAcrossCuts.BidirectionalIntegrationTarget` | def | open_proposition | MATHLIB, IIT, CAUSALMACRO |
| `Knowledge.Consciousness.SelfModelSemantics.AccurateSelfModel` | def | definition_or_model | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.SelfModelSemantics.SelfDiscrimination` | def | definition_or_model | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.SelfModelSemantics.MonitorStep` | def | definition_or_model | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.SelfModelSemantics.accurate_requires_discrimination` | theorem | proof_draft | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.SelfModelSemantics.same_self_same_prediction` | theorem | proof_draft | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.SelfModelSemantics.EndogenousSelfMonitoringTarget` | def | open_proposition | MATHLIB, HOT, AI-CONSCIOUSNESS |
| `Knowledge.Emergence.OrderParameters.MacroClosed` | def | definition_or_model | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.MacroCollision` | def | definition_or_model | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.EffectiveInteraction` | def | definition_or_model | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.macro_collision_preserved` | theorem | proof_draft | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.hidden_micro_refutes_closure` | theorem | proof_draft | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.macro_effect_requires_micro_effect` | theorem | proof_draft | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.OrderParameters.AutonomousMacroDynamicsTarget` | def | open_proposition | MATHLIB, CAUSALMACRO, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.active` | def | definition_or_model | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.cooperative` | def | definition_or_model | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.suppressive` | def | definition_or_model | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.cooperative_example` | theorem | proof_draft | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.suppression_example` | theorem | proof_draft | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.no_cooperative_with_nonpositive` | theorem | proof_draft | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.cooperative_requires_positive` | theorem | proof_draft | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.CollectiveThresholds.EmergentThresholdAssemblyTarget` | def | open_proposition | MATHLIB, DENDRITES, AVALANCHES |
| `Knowledge.Emergence.RedundancyAndRobustness.Replicated` | def | definition_or_model | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.Survives` | def | definition_or_model | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.NecessaryComponent` | def | definition_or_model | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.replication_survives` | theorem | proof_draft | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.survival_monotone` | theorem | proof_draft | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.empty_no_survival` | theorem | proof_draft | MATHLIB, DEGENERACY |
| `Knowledge.Emergence.RedundancyAndRobustness.DistributedFunctionalRobustnessTarget` | def | open_proposition | MATHLIB, DEGENERACY |
| `Knowledge.CrossDomain.LocalSufficiency.Realizable` | def | definition_or_model | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.enrich` | def | definition_or_model | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.FiberConflict` | def | definition_or_model | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.conflict_impossible` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.enrichment_preserves` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.redundant_enrichment` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.enrichment_must_distinguish` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.LocalSufficiency.MinimalLocalEnrichmentTarget` | def | open_proposition | MATHLIB, NERVA-COUPLING, INFOMORPHIC |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.Retains` | def | definition_or_model | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.PositiveGain` | def | definition_or_model | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.BudgetedPair` | def | definition_or_model | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.retention_composes` | theorem | proof_draft | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.full_budget_conflict` | theorem | proof_draft | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.gain_cost_lower_bound` | theorem | proof_draft | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.RetentionPlasticityBounds.RetentionAndAcquisitionTarget` | def | open_proposition | MATHLIB, BENNA, NERVA-HORIZON, PLASTICITY |
| `Knowledge.CrossDomain.NativeReadout.Decodable` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.NativeRecall` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.NativeBlind` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.native_implies_decodable` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.blind_blocks_recall` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.decodability_not_native` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.NativeReadout.NativeMemoryRescueTarget` | def | open_proposition | MATHLIB, NERVA-DEFERRED, NERVA-FRAME |
| `Knowledge.CrossDomain.CausalFactorialDesign.Factorial` | structure | definition_or_model | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.mainA` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.mainB` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.interaction` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.Additive` | def | definition_or_model | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.interaction_zero_iff` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.total_effect_decomposition` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.second_context_A` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.positive_interaction_changes_effect` | theorem | proof_draft | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.CausalFactorialDesign.CausalIsolationTarget` | def | open_proposition | MATHLIB, NERVA-DEFERRED, EFFECTOME |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.Influences` | def | definition_or_model | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.StructuralSufficiency` | def | definition_or_model | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.StructuralNecessity` | def | definition_or_model | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.identity_no_influence` | theorem | proof_draft | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.constant_readout_no_influence` | theorem | proof_draft | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.existing_edge_not_sufficient` | theorem | proof_draft | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralEffectiveMismatch.EffectiveGraphIdentificationTarget` | def | open_proposition | MATHLIB, EFFECTOME, CONNECTOME, NERVA-DEFERRED |
| `Knowledge.Counterexamples.InformationAndDynamics.coupledStep` | def | definition_or_model | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.constantStep` | def | definition_or_model | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.identityStep` | def | definition_or_model | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.xorRead` | def | definition_or_model | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.recurrence_no_discrimination` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.bijective_no_change` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.pair_has_cross_dependence` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.xor_not_first_only` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.InformationAndDynamics.same_count_different_sequence` | theorem | proof_draft | MATHLIB, NERVA-COUPLING, AI-CONSCIOUSNESS |
| `Knowledge.Counterexamples.ProxyFailures.boundedOscillator` | def | definition_or_model | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.synchronous` | def | definition_or_model | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.readConstant` | def | definition_or_model | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.storeIdentity` | def | definition_or_model | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.oscillation_no_fixed_point` | theorem | proof_draft | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.oscillator_period_two` | theorem | proof_draft | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.synchrony_has_no_independent_pair` | theorem | proof_draft | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.Counterexamples.ProxyFailures.constant_readout_hides_state` | theorem | proof_draft | MATHLIB, NERVA-FRAME, COGITATE |
| `Knowledge.OpenProblems.IntegratedResearch.RobustLocalAcquisitionQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.UnsupervisedAllocationQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.PersistentPlasticityQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.NativeGeneralizationQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.StructureBudgetQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.RobustCausalRecallQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.ContextualInterferenceQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.EmergentSelfModelQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |
| `Knowledge.OpenProblems.IntegratedResearch.AdaptiveIntegrationQuestion` | def | open_proposition | MATHLIB, NERVA-FRAME, NERVA-COUPLING, NERVA-HORIZON, NERVA-DEFERRED |

## Ergänzungen v0.4

### [Knowledge.Foundations.BehavioralEquivalence](lean/Knowledge/Foundations/BehavioralEquivalence.lean) — Behavioral equivalence and sufficient state

- `Knowledge.Foundations.BehavioralEquivalence.Behavior` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.Sufficient` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.ExactRepresentation` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.behavior_refl` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.behavior_symm` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.behavior_trans` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.exact_sufficient` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.insufficient_of_future_difference` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralEquivalence.MinimalPredictiveStateTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME

### [Knowledge.Foundations.InterventionalEquivalence](lean/Knowledge/Foundations/InterventionalEquivalence.lean) — Observations versus interventions

- `Knowledge.Foundations.InterventionalEquivalence.ObservationalAgreement` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.InterventionalAgreement` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.IdentifiesEffect` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.nonidentifiable` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.HasEffect` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.effect_symmetric` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.no_self_effect` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionalEquivalence.InterventionDesignTarget` — def, open_proposition, MATHLIB, EFFECTOME

### [Knowledge.Mathematics.BayesianUpdates](lean/Knowledge/Mathematics/BayesianUpdates.lean) — Binary Bayesian evidence and posterior odds

- `Knowledge.Mathematics.BayesianUpdates.evidence` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.posterior` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.evidence_nonneg` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.evidence_pos` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.posterior_nonneg` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.posterior_le_one` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.uninformative_evidence` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.posterior_increases` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.BayesianUpdates.LocalBayesianApproximationTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.Mathematics.MartingaleDrift](lean/Knowledge/Mathematics/MartingaleDrift.lean) — Conditional drift and bounded accumulation

- `Knowledge.Mathematics.MartingaleDrift.BoundedDrift` — def, definition_or_model, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.NonpositiveDrift` — def, definition_or_model, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.drift_upper` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.drift_lower` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.bounded_displacement` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.nonpositive_upper` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.MartingaleDrift.ConditionalMeanZeroTarget` — def, open_proposition, MATHLIB, ZENKE

### [Knowledge.Mathematics.TransientAmplification](lean/Knowledge/Mathematics/TransientAmplification.lean) — Transient gain without unstable eigenvalues: triangular toy model

- `Knowledge.Mathematics.TransientAmplification.step` — def, definition_or_model, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.response` — def, definition_or_model, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.first_response` — theorem, proof_draft, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.second_response` — theorem, proof_draft, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.initial_amplification` — theorem, proof_draft, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.nilpotent_two` — theorem, proof_draft, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.large_transient_and_exact_reset` — theorem, proof_draft, MATHLIB, MEMTRACE, FEEDMEM
- `Knowledge.Mathematics.TransientAmplification.LongTransientTarget` — def, open_proposition, MATHLIB, MEMTRACE, FEEDMEM

### [Knowledge.Mathematics.RobustMargins](lean/Knowledge/Mathematics/RobustMargins.lean) — Separation and perturbation margins

- `Knowledge.Mathematics.RobustMargins.Margin` — def, definition_or_model, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.Perturbation` — def, definition_or_model, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.perturbed_margin` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.robust_order` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.threshold_robust` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.below_threshold_robust` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.Mathematics.RobustMargins.RobustClassifierTarget` — def, open_proposition, MATHLIB, HOPFIELD

### [Knowledge.Mathematics.OptimalLinearFusion](lean/Knowledge/Mathematics/OptimalLinearFusion.lean) — Unbiased fusion of independent estimates

- `Knowledge.Mathematics.OptimalLinearFusion.fused` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.variance` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.optimalWeight` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.equal_estimates` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.fusion_interval` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.equal_variance_reduction` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.optimality_identity` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.variance_lower_bound` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.OptimalLinearFusion.CorrelatedFusionTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.ComputerScience.GraphCuts](lean/Knowledge/ComputerScience/GraphCuts.lean) — Graph cuts and directed paths

- `Knowledge.ComputerScience.GraphCuts.Path` — inductive, definition_or_model, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.ClosedCut` — def, definition_or_model, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.path_stays` — theorem, proof_draft, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.disconnected_by_cut` — theorem, proof_draft, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.EdgeSubgraph` — def, definition_or_model, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.path_monotone` — theorem, proof_draft, MATHLIB, CONNECTOME, EFFECTOME
- `Knowledge.ComputerScience.GraphCuts.EffectiveReachabilityTarget` — def, open_proposition, MATHLIB, CONNECTOME, EFFECTOME

### [Knowledge.ComputerScience.CausalSchedules](lean/Knowledge/ComputerScience/CausalSchedules.lean) — Event order, commutation and noncommutation

- `Knowledge.ComputerScience.CausalSchedules.Commute` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.Invariant` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.commute_symm` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.commute_identity` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.commute_observable` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.composite_invariant` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.order_counterexample` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.CausalSchedules.SchedulerIndependenceTarget` — def, open_proposition, MATHLIB, NERVA-CORE

### [Knowledge.ComputerScience.BoundedCommunication](lean/Knowledge/ComputerScience/BoundedCommunication.lean) — Message alphabets and distinguishable decisions

- `Knowledge.ComputerScience.BoundedCommunication.Protocol` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BoundedCommunication.identical_message` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BoundedCommunication.injective_encoding_required` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BoundedCommunication.alphabet_lower_bound` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BoundedCommunication.CommunicationTarget` — def, open_proposition, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BoundedCommunication.ChannelNoiseTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.ArtificialIntelligence.PredictiveStates](lean/Knowledge/ArtificialIntelligence/PredictiveStates.lean) — Predictive equivalence for finite or arbitrary histories

- `Knowledge.ArtificialIntelligence.PredictiveStates.PredictivelyEqual` — def, definition_or_model, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.Sufficient` — def, definition_or_model, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.NoRedundancy` — def, definition_or_model, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.exact_predictive_partition` — theorem, proof_draft, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.prediction_requires_separation` — theorem, proof_draft, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.refine_sufficient` — theorem, proof_draft, MATHLIB, CAUSALSTATE, PREDINFO
- `Knowledge.ArtificialIntelligence.PredictiveStates.MinimalPredictivePartitionTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, PREDINFO

### [Knowledge.ArtificialIntelligence.LocalErrorBounds](lean/Knowledge/ArtificialIntelligence/LocalErrorBounds.lean) — Indistinguishable inputs impose minimax error

- `Knowledge.ArtificialIntelligence.LocalErrorBounds.worstError` — def, definition_or_model, MATHLIB, NERVA-COUPLING
- `Knowledge.ArtificialIntelligence.LocalErrorBounds.worst_error_lower_bound` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.ArtificialIntelligence.LocalErrorBounds.midpoint_optimal` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.ArtificialIntelligence.LocalErrorBounds.collision_bound` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.ArtificialIntelligence.LocalErrorBounds.UniformAccuracyTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING

### [Knowledge.ArtificialIntelligence.LearningCurves](lean/Knowledge/ArtificialIntelligence/LearningCurves.lean) — Distinguish acquisition, retention and accumulated error

- `Knowledge.ArtificialIntelligence.LearningCurves.Gain` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.Forgetting` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.AcquisitionAt` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.RetentionAt` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.forgetting_nonneg` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.forgetting_zero_of_improved` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.retention_implies_score` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.gain_telescopes` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.ArtificialIntelligence.LearningCurves.LifelongLearningTarget` — def, open_proposition, MATHLIB, PLASTICITY, NERVA-HORIZON

### [Knowledge.ArtificialIntelligence.NoiseRobustRecall](lean/Knowledge/ArtificialIntelligence/NoiseRobustRecall.lean) — Error-correcting association and ambiguity

- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.Corrects` — def, definition_or_model, MATHLIB, HOPFIELD
- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.DisjointNoise` — def, definition_or_model, MATHLIB, HOPFIELD
- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.correction_implies_disjoint` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.ambiguous_recall_impossible` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.exact_recall` — theorem, proof_draft, MATHLIB, HOPFIELD
- `Knowledge.ArtificialIntelligence.NoiseRobustRecall.EmergentCorrectionTarget` — def, open_proposition, MATHLIB, HOPFIELD

### [Knowledge.Neurobiology.TripletPlasticity](lean/Knowledge/Neurobiology/TripletPlasticity.lean) — Pair versus triplet local plasticity toy rules

- `Knowledge.Neurobiology.TripletPlasticity.pair` — def, definition_or_model, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.triplet` — def, definition_or_model, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.triplet_reduces_pair` — theorem, proof_draft, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.triplet_extra_term` — theorem, proof_draft, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.third_trace_sensitivity` — theorem, proof_draft, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.missing_pre_zero` — theorem, proof_draft, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.PairSufficiencyTarget` — def, open_proposition, TRIPLET, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TripletPlasticity.nonzero_triplet_not_pair_sufficient` — theorem, proof_draft, TRIPLET, STDP, NERVA-CORE

### [Knowledge.Neurobiology.SlidingThresholdBCM](lean/Knowledge/Neurobiology/SlidingThresholdBCM.lean) — BCM-inspired sliding threshold and selectivity

- `Knowledge.Neurobiology.SlidingThresholdBCM.drive` — def, definition_or_model, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.thresholdStep` — def, definition_or_model, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.depression` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.potentiation` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.at_threshold` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.threshold_fixed` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.threshold_error` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.threshold_nonneg` — theorem, proof_draft, TRIPLET, ZENKE
- `Knowledge.Neurobiology.SlidingThresholdBCM.SelectivePlasticityTarget` — def, open_proposition, TRIPLET, ZENKE

### [Knowledge.Neurobiology.DivisiveGain](lean/Knowledge/Neurobiology/DivisiveGain.lean) — Divisive normalization toy model

- `Knowledge.Neurobiology.DivisiveGain.normalized` — def, definition_or_model, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.normalized_nonneg` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.normalized_le_one` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.gain_decreases_with_pool` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.same_pool_order` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.zero_input` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Neurobiology.DivisiveGain.SelectivityUnderNormalizationTarget` — def, open_proposition, MATHLIB, ZENKE

### [Knowledge.Neurobiology.RefractoryDynamics](lean/Knowledge/Neurobiology/RefractoryDynamics.lean) — Refractory timing and firing-rate limitations

- `Knowledge.Neurobiology.RefractoryDynamics.Allowed` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.Neurobiology.RefractoryDynamics.RefractoryTrain` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.Neurobiology.RefractoryDynamics.minimum_elapsed` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Neurobiology.RefractoryDynamics.count_budget` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Neurobiology.RefractoryDynamics.positive_refractory_strict` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Neurobiology.RefractoryDynamics.EventTimingTarget` — def, open_proposition, MATHLIB, NERVA-CORE

### [Knowledge.Neurobiology.SpikeFrequencyAdaptation](lean/Knowledge/Neurobiology/SpikeFrequencyAdaptation.lean) — Activity-dependent intrinsic adaptation

- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.adaptationStep` — def, definition_or_model, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.effectiveDrive` — def, definition_or_model, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.adaptation_nonneg` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.spike_increases_adaptation` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.adaptation_reduces_drive` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.silence_relaxation` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.constant_drive_fixed` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.SpikeFrequencyAdaptation.AdaptationStabilityTarget` — def, open_proposition, MATHLIB, ZENKE, DEGENERACY

### [Knowledge.Neurobiology.DendriticNonlinearity](lean/Knowledge/Neurobiology/DendriticNonlinearity.lean) — Coincidence detection and nonlinear subunits

- `Knowledge.Neurobiology.DendriticNonlinearity.linear` — def, definition_or_model, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.nonlinear` — def, definition_or_model, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.single_input_equivalence` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.nonlinear_synergy` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.supralinear` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.same_sum_different_output` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.DendriticNonlinearity.DendriticBindingTarget` — def, open_proposition, MATHLIB, DENDRITES

### [Knowledge.Neurobiology.ConsolidationSwitch](lean/Knowledge/Neurobiology/ConsolidationSwitch.lean) — Bistable local stabilization with hysteresis

- `Knowledge.Neurobiology.ConsolidationSwitch.switch` — def, definition_or_model, MATHLIB, BENNA, TAGGING
- `Knowledge.Neurobiology.ConsolidationSwitch.above_high` — theorem, proof_draft, MATHLIB, BENNA, TAGGING
- `Knowledge.Neurobiology.ConsolidationSwitch.below_low` — theorem, proof_draft, MATHLIB, BENNA, TAGGING
- `Knowledge.Neurobiology.ConsolidationSwitch.middle_retains` — theorem, proof_draft, MATHLIB, BENNA, TAGGING
- `Knowledge.Neurobiology.ConsolidationSwitch.same_input_two_stable_states` — theorem, proof_draft, MATHLIB, BENNA, TAGGING
- `Knowledge.Neurobiology.ConsolidationSwitch.ConsolidationThresholdTarget` — def, open_proposition, MATHLIB, BENNA, TAGGING

### [Knowledge.Neurobiology.FeedforwardMemory](lean/Knowledge/Neurobiology/FeedforwardMemory.lean) — Delay-chain memory without feedback

- `Knowledge.Neurobiology.FeedforwardMemory.step` — def, definition_or_model, MATHLIB, FEEDMEM, MEMTRACE
- `Knowledge.Neurobiology.FeedforwardMemory.current_input` — theorem, proof_draft, MATHLIB, FEEDMEM, MEMTRACE
- `Knowledge.Neurobiology.FeedforwardMemory.one_step_delay` — theorem, proof_draft, MATHLIB, FEEDMEM, MEMTRACE
- `Knowledge.Neurobiology.FeedforwardMemory.two_step_delay` — theorem, proof_draft, MATHLIB, FEEDMEM, MEMTRACE
- `Knowledge.Neurobiology.FeedforwardMemory.initial_state_erased` — theorem, proof_draft, MATHLIB, FEEDMEM, MEMTRACE
- `Knowledge.Neurobiology.FeedforwardMemory.ThreeStepMemoryTarget` — def, open_proposition, MATHLIB, FEEDMEM, MEMTRACE

### [Knowledge.Neurobiology.ActivitySilentMemory](lean/Knowledge/Neurobiology/ActivitySilentMemory.lean) — Latent storage and cue-dependent readout

- `Knowledge.Neurobiology.ActivitySilentMemory.read` — def, definition_or_model, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.decayStep` — def, definition_or_model, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.no_cue_silent` — theorem, proof_draft, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.cue_recovers` — theorem, proof_draft, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.silent_does_not_imply_equal_memory` — theorem, proof_draft, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.recovery_after_decay` — theorem, proof_draft, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.cue_gain` — theorem, proof_draft, MATHLIB, SHORTTERM, BENNA
- `Knowledge.Neurobiology.ActivitySilentMemory.LatentRecallTarget` — def, open_proposition, MATHLIB, SHORTTERM, BENNA

### [Knowledge.Intelligence.PartialObservation](lean/Knowledge/Intelligence/PartialObservation.lean) — Perceptual aliasing and history-dependent decisions

- `Knowledge.Intelligence.PartialObservation.ReactiveSuccess` — def, definition_or_model, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.HistorySuccess` — def, definition_or_model, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.reactive_aliasing` — theorem, proof_draft, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.historical_aliasing` — theorem, proof_draft, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.GoalSufficientHistory` — def, definition_or_model, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.successful_history_sufficient` — theorem, proof_draft, MATHLIB, CAUSALSTATE, CHOLLET
- `Knowledge.Intelligence.PartialObservation.EmergentHistoryPolicyTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, CHOLLET

### [Knowledge.Intelligence.SensorimotorPrediction](lean/Knowledge/Intelligence/SensorimotorPrediction.lean) — Action-conditioned prediction and sensory cancellation

- `Knowledge.Intelligence.SensorimotorPrediction.sensory` — def, definition_or_model, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.compensate` — def, definition_or_model, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.exact_cancellation` — theorem, proof_draft, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.residual_error` — theorem, proof_draft, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.error_bound` — theorem, proof_draft, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.same_observation_different_world` — theorem, proof_draft, MATHLIB, PREDICTIVE
- `Knowledge.Intelligence.SensorimotorPrediction.ActionDisambiguationTarget` — def, open_proposition, MATHLIB, PREDICTIVE

### [Knowledge.Intelligence.PlanningHorizons](lean/Knowledge/Intelligence/PlanningHorizons.lean) — Finite-horizon planning and delayed consequences

- `Knowledge.Intelligence.PlanningHorizons.execute` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.CanReach` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.execute_append` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.reach_self` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.reach_monotone` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.reach_compose` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.PlanningHorizons.AutonomousPlanningTarget` — def, open_proposition, MATHLIB, LEGG

### [Knowledge.Consciousness.AccessBottlenecks](lean/Knowledge/Consciousness/AccessBottlenecks.lean) — Operational accessibility through intermediate representations

- `Knowledge.Consciousness.AccessBottlenecks.Accesses` — def, definition_or_model, MATHLIB, GNWT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.AccessBottlenecks.access_requires_separation` — theorem, proof_draft, MATHLIB, GNWT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.AccessBottlenecks.access_composition` — theorem, proof_draft, MATHLIB, GNWT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.AccessBottlenecks.joint_access` — theorem, proof_draft, MATHLIB, GNWT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.AccessBottlenecks.BroadcastTarget` — def, open_proposition, MATHLIB, GNWT, AI-CONSCIOUSNESS

### [Knowledge.Consciousness.DifferentiationIntegration](lean/Knowledge/Consciousness/DifferentiationIntegration.lean) — Operational differentiation and joint dependence

- `Knowledge.Consciousness.DifferentiationIntegration.DependsLeft` — def, definition_or_model, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.DependsRight` — def, definition_or_model, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.JointDependence` — def, definition_or_model, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.left_only_no_joint` — theorem, proof_draft, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.right_only_no_joint` — theorem, proof_draft, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.xor_joint` — theorem, proof_draft, MATHLIB, IIT, PCI
- `Knowledge.Consciousness.DifferentiationIntegration.IntegrationBeyondDependenceTarget` — def, open_proposition, MATHLIB, IIT, PCI

### [Knowledge.Emergence.ConsensusDynamics](lean/Knowledge/Emergence/ConsensusDynamics.lean) — Pairwise consensus and invariant mean

- `Knowledge.Emergence.ConsensusDynamics.step` — def, definition_or_model, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.sum_preserved` — theorem, proof_draft, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.difference_multiplier` — theorem, proof_draft, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.exact_consensus` — theorem, proof_draft, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.consensus_fixed` — theorem, proof_draft, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.consensus_contracts` — theorem, proof_draft, MATHLIB, CAUSALMACRO
- `Knowledge.Emergence.ConsensusDynamics.DistributedConsensusTarget` — def, open_proposition, MATHLIB, CAUSALMACRO

### [Knowledge.Emergence.ThresholdCascades](lean/Knowledge/Emergence/ThresholdCascades.lean) — Monotone threshold cascades on finite networks

- `Knowledge.Emergence.ThresholdCascades.drive` — def, definition_or_model, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.Activated` — def, definition_or_model, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.drive_empty` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.drive_insert` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.drive_monotone` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.activation_monotone` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.ThresholdCascades.CascadeTarget` — def, open_proposition, MATHLIB, AVALANCHES

### [Knowledge.CrossDomain.PredictiveLocality](lean/Knowledge/CrossDomain/PredictiveLocality.lean) — Local observations and predictive sufficient statistics

- `Knowledge.CrossDomain.PredictiveLocality.LocalPredictor` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-COUPLING
- `Knowledge.CrossDomain.PredictiveLocality.local_prediction_sufficient` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-COUPLING
- `Knowledge.CrossDomain.PredictiveLocality.local_prediction_impossible` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-COUPLING
- `Knowledge.CrossDomain.PredictiveLocality.added_trace_must_separate` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-COUPLING
- `Knowledge.CrossDomain.PredictiveLocality.LocalPredictiveTraceTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-COUPLING

### [Knowledge.CrossDomain.RobustNativeReadout](lean/Knowledge/CrossDomain/RobustNativeReadout.lean) — Robust native recall and latent memory

- `Knowledge.CrossDomain.RobustNativeReadout.NativeSelectivity` — def, definition_or_model, MATHLIB, NERVA-DEFERRED, HOPFIELD
- `Knowledge.CrossDomain.RobustNativeReadout.robust_native` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, HOPFIELD
- `Knowledge.CrossDomain.RobustNativeReadout.silent_target_cannot_select` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, HOPFIELD
- `Knowledge.CrossDomain.RobustNativeReadout.gain_not_enough` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, HOPFIELD
- `Knowledge.CrossDomain.RobustNativeReadout.NativeRecallUnderInterferenceTarget` — def, open_proposition, MATHLIB, NERVA-DEFERRED, HOPFIELD

### [Knowledge.CrossDomain.SynapticObservationLimits](lean/Knowledge/CrossDomain/SynapticObservationLimits.lean) — Triplet sensitivity and local observation completeness

- `Knowledge.CrossDomain.SynapticObservationLimits.same_pair_distinct_triplet` — theorem, proof_draft, TRIPLET, NERVA-COUPLING, MATHLIB
- `Knowledge.CrossDomain.SynapticObservationLimits.pair_only_error_bound` — theorem, proof_draft, TRIPLET, NERVA-COUPLING, MATHLIB
- `Knowledge.CrossDomain.SynapticObservationLimits.HigherOrderPlasticityTarget` — def, open_proposition, TRIPLET, NERVA-COUPLING, MATHLIB

### [Knowledge.Counterexamples.CausalConfounding](lean/Knowledge/Counterexamples/CausalConfounding.lean) — Observationally identical systems with different interventions

- `Knowledge.Counterexamples.CausalConfounding.modelOne` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.modelTwo` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.interveneOne` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.interveneTwo` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.observational_equivalence` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.intervention_difference` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Counterexamples.CausalConfounding.no_observation_only_identification` — theorem, proof_draft, MATHLIB, EFFECTOME

### [Knowledge.Counterexamples.ProxyAndAccuracy](lean/Knowledge/Counterexamples/ProxyAndAccuracy.lean) — Equal aggregate accuracy with unequal task retention

- `Knowledge.Counterexamples.ProxyAndAccuracy.mean` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.Counterexamples.ProxyAndAccuracy.Retained` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.Counterexamples.ProxyAndAccuracy.same_mean_different_retention` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.Counterexamples.ProxyAndAccuracy.average_can_hide_loss` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.Counterexamples.ProxyAndAccuracy.improvement_can_hide_loss` — theorem, proof_draft, MATHLIB, PLASTICITY

### [Knowledge.OpenProblems.PredictiveAndCausalAgenda](lean/Knowledge/OpenProblems/PredictiveAndCausalAgenda.lean) — Open interdisciplinary targets

- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.OnlinePredictivePartitionTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE
- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.CausalMechanismIdentificationTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE
- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.ResourceEfficientRecallTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE
- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.PersistentAdaptiveTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE
- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.ContextualGeneralizationTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE
- `Knowledge.OpenProblems.PredictiveAndCausalAgenda.CausalIntegrationWithoutBroadcastTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME, MEMTRACE

### [Knowledge.Mathematics.LyapunovDecrease](lean/Knowledge/Mathematics/LyapunovDecrease.lean) — Finite-time progress under uniform Lyapunov decrease

- `Knowledge.Mathematics.LyapunovDecrease.DecreasesUntil` — def, definition_or_model, MATHLIB, ZENKE
- `Knowledge.Mathematics.LyapunovDecrease.uniform_decrease_bound` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.LyapunovDecrease.progress_required` — theorem, proof_draft, MATHLIB, ZENKE
- `Knowledge.Mathematics.LyapunovDecrease.LyapunovCertificateTarget` — def, open_proposition, MATHLIB, ZENKE

### [Knowledge.Mathematics.SpectralToy](lean/Knowledge/Mathematics/SpectralToy.lean) — Two-mode stability and antisymmetric memory

- `Knowledge.Mathematics.SpectralToy.step` — def, definition_or_model, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.common_mode` — theorem, proof_draft, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.differential_mode` — theorem, proof_draft, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.differential_preserved` — theorem, proof_draft, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.common_mode_erased` — theorem, proof_draft, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.StableSelectiveModesTarget` — def, open_proposition, MATHLIB, BALANCEDMEM
- `Knowledge.Mathematics.SpectralToy.example_modes` — theorem, proof_draft, MATHLIB, BALANCEDMEM

### [Knowledge.ComputerScience.TraceCompression](lean/Knowledge/ComputerScience/TraceCompression.lean) — Finite history compression and collision limits

- `Knowledge.ComputerScience.TraceCompression.Lossless` — def, definition_or_model, MATHLIB, SHANNON, CAUSALSTATE
- `Knowledge.ComputerScience.TraceCompression.lossless_injective` — theorem, proof_draft, MATHLIB, SHANNON, CAUSALSTATE
- `Knowledge.ComputerScience.TraceCompression.no_lossless_smaller` — theorem, proof_draft, MATHLIB, SHANNON, CAUSALSTATE
- `Knowledge.ComputerScience.TraceCompression.TaskLossless` — def, definition_or_model, MATHLIB, SHANNON, CAUSALSTATE
- `Knowledge.ComputerScience.TraceCompression.lossless_task` — theorem, proof_draft, MATHLIB, SHANNON, CAUSALSTATE
- `Knowledge.ComputerScience.TraceCompression.OnlineCompressionTarget` — def, open_proposition, MATHLIB, SHANNON, CAUSALSTATE

### [Knowledge.ArtificialIntelligence.ContrastiveMargins](lean/Knowledge/ArtificialIntelligence/ContrastiveMargins.lean) — Negative controls and selective learning scores

- `Knowledge.ArtificialIntelligence.ContrastiveMargins.Selective` — def, definition_or_model, MATHLIB, NERVA-DEFERRED
- `Knowledge.ArtificialIntelligence.ContrastiveMargins.selective_beats_balanced` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.ArtificialIntelligence.ContrastiveMargins.uniform_boost_no_change` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.ArtificialIntelligence.ContrastiveMargins.no_gain_no_selection` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.ArtificialIntelligence.ContrastiveMargins.SequentialSelectiveTarget` — def, open_proposition, MATHLIB, NERVA-DEFERRED

### [Knowledge.Neurobiology.ShuntingInhibition](lean/Knowledge/Neurobiology/ShuntingInhibition.lean) — Conductance-like inhibition separates drive and gain

- `Knowledge.Neurobiology.ShuntingInhibition.response` — def, definition_or_model, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.ShuntingInhibition.no_exc_no_response` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.ShuntingInhibition.inhibition_weakens` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.ShuntingInhibition.gain_ratio` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.ShuntingInhibition.ShuntingSelectivityTarget` — def, open_proposition, MATHLIB, INHIBITION

### [Knowledge.Neurobiology.HomeostaticScaling](lean/Knowledge/Neurobiology/HomeostaticScaling.lean) — Multiplicative synaptic scaling and relative structure

- `Knowledge.Neurobiology.HomeostaticScaling.scaled` — def, definition_or_model, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.HomeostaticScaling.scaling_preserves_order` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.HomeostaticScaling.scaling_preserves_ratio` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.HomeostaticScaling.scaling_composes` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.HomeostaticScaling.zero_scaling_erases` — theorem, proof_draft, MATHLIB, ZENKE, DEGENERACY
- `Knowledge.Neurobiology.HomeostaticScaling.ScalingPreservesRecallTarget` — def, open_proposition, MATHLIB, ZENKE, DEGENERACY

### [Knowledge.Neurobiology.TemporalCoincidence](lean/Knowledge/Neurobiology/TemporalCoincidence.lean) — Coincidence windows, delays and pathway specificity

- `Knowledge.Neurobiology.TemporalCoincidence.arrival` — def, definition_or_model, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.Coincident` — def, definition_or_model, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.coincidence_symm` — theorem, proof_draft, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.coincidence_monotone` — theorem, proof_draft, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.equal_arrival` — theorem, proof_draft, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.delay_can_break_coincidence` — theorem, proof_draft, MATHLIB, STDP, NERVA-CORE
- `Knowledge.Neurobiology.TemporalCoincidence.DelayAlignmentTarget` — def, open_proposition, MATHLIB, STDP, NERVA-CORE

### [Knowledge.Intelligence.ExplorationValue](lean/Knowledge/Intelligence/ExplorationValue.lean) — Information value of active discrimination

- `Knowledge.Intelligence.ExplorationValue.Separates` — def, definition_or_model, MATHLIB, CHOLLET, CAUSALSTATE
- `Knowledge.Intelligence.ExplorationValue.PassiveAmbiguity` — def, definition_or_model, MATHLIB, CHOLLET, CAUSALSTATE
- `Knowledge.Intelligence.ExplorationValue.Distinguishable` — def, definition_or_model, MATHLIB, CHOLLET, CAUSALSTATE
- `Knowledge.Intelligence.ExplorationValue.active_breaks_alias` — theorem, proof_draft, MATHLIB, CHOLLET, CAUSALSTATE
- `Knowledge.Intelligence.ExplorationValue.no_action_no_separation` — theorem, proof_draft, MATHLIB, CHOLLET, CAUSALSTATE
- `Knowledge.Intelligence.ExplorationValue.DiagnosticPolicyTarget` — def, open_proposition, MATHLIB, CHOLLET, CAUSALSTATE

### [Knowledge.Consciousness.ReportConfounds](lean/Knowledge/Consciousness/ReportConfounds.lean) — Behavioral report does not identify internal mechanisms

- `Knowledge.Consciousness.ReportConfounds.ReportIdentifies` — def, definition_or_model, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.ReportConfounds.identical_report_distinct_indicator` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.ReportConfounds.injective_report_identifies` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.ReportConfounds.ReportIndependentTestTarget` — def, open_proposition, MATHLIB, AI-CONSCIOUSNESS, COGITATE

### [Knowledge.CrossDomain.SelectiveStability](lean/Knowledge/CrossDomain/SelectiveStability.lean) — Distinguish common-mode suppression from memory erasure

- `Knowledge.CrossDomain.SelectiveStability.stable_common_preserves_difference` — theorem, proof_draft, MATHLIB, BALANCEDMEM, NERVA-HORIZON
- `Knowledge.CrossDomain.SelectiveStability.nonzero_memory_survives` — theorem, proof_draft, MATHLIB, BALANCEDMEM, NERVA-HORIZON
- `Knowledge.CrossDomain.SelectiveStability.SelectiveStabilizationTarget` — def, open_proposition, MATHLIB, BALANCEDMEM, NERVA-HORIZON



## Ergänzungen v0.5

### [Knowledge.Foundations.ObservationRefinement](lean/Knowledge/Foundations/ObservationRefinement.lean) — Information refinement and decision feasibility

- `Knowledge.Foundations.ObservationRefinement.Refines` — def, definition_or_model, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.Solves` — def, definition_or_model, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.refinement_refl` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.refinement_trans` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.refine_preserves_solution` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.pair_refines_left` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.pair_refines_right` — theorem, proof_draft, MATHLIB, NERVA-COUPLING
- `Knowledge.Foundations.ObservationRefinement.MinimalSufficientTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING

### [Knowledge.Foundations.InvariantRelations](lean/Knowledge/Foundations/InvariantRelations.lean) — Relational invariants and paired trajectories

- `Knowledge.Foundations.InvariantRelations.PairedClosed` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.evolve` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.paired_evolution` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.equality_closed` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.intersect_closed` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.OutputRespects` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.InvariantRelations.invariant_readout` — theorem, proof_draft, MATHLIB, NERVA-FRAME

### [Knowledge.Mathematics.FiniteCodeDistance](lean/Knowledge/Mathematics/FiniteCodeDistance.lean) — Hamming-like distance and unique decoding

- `Knowledge.Mathematics.FiniteCodeDistance.disagreement` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.Separates` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.disagreement_self` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.disagreement_symm` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.disagreement_le_length` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.positive_separation_injective` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteCodeDistance.UniqueDecodingTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.Mathematics.CovarianceIdentities](lean/Knowledge/Mathematics/CovarianceIdentities.lean) — Covariance under affine transformation and common signals

- `Knowledge.Mathematics.CovarianceIdentities.covariance` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.variance` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.cov_translation` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.cov_scaling` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.variance_scaling` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.common_signal_covariance` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.CovarianceIdentities.CausalFromCovarianceClaim` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.Mathematics.DiscreteHazards](lean/Knowledge/Mathematics/DiscreteHazards.lean) — Survival probabilities and changing hazards

- `Knowledge.Mathematics.DiscreteHazards.survival` — def, definition_or_model, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.hazardValid` — def, definition_or_model, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.survival_zero` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.survival_succ` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.survival_nonnegative` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.survival_nonincreasing` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.no_hazard_preserves` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Mathematics.DiscreteHazards.VariableHazardTarget` — def, open_proposition, MATHLIB, CASCADE, BOUNDED-SYNAPSES

### [Knowledge.Mathematics.RateDistortionToy](lean/Knowledge/Mathematics/RateDistortionToy.lean) — Finite reconstruction and distortion budget

- `Knowledge.Mathematics.RateDistortionToy.distortion` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.RateDistortionToy.Within` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.RateDistortionToy.distortion_nonneg` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.RateDistortionToy.midpoint_equal_error` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.RateDistortionToy.shared_code_distance` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.RateDistortionToy.FiniteDistortionTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.Mathematics.PhaseDifference](lean/Knowledge/Mathematics/PhaseDifference.lean) — Circular phase offsets and synchrony limitations

- `Knowledge.Mathematics.PhaseDifference.offset` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.align` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.common_shift` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.delay_compensation` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.aligned_different_emission` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.PhaseLocked` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Mathematics.PhaseDifference.PhaseLockingTarget` — def, open_proposition, MATHLIB, POLYCHRONY

### [Knowledge.Mathematics.DiscreteSensitivity](lean/Knowledge/Mathematics/DiscreteSensitivity.lean) — Finite difference, superposition and nonlinear interaction

- `Knowledge.Mathematics.DiscreteSensitivity.interaction` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Mathematics.DiscreteSensitivity.additive_zero` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Mathematics.DiscreteSensitivity.bilinear_interaction` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Mathematics.DiscreteSensitivity.one_input_zero` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Mathematics.DiscreteSensitivity.constant_shift` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Mathematics.DiscreteSensitivity.InteractionDetectableTarget` — def, open_proposition, MATHLIB, EFFECTOME

### [Knowledge.ComputerScience.PersistentState](lean/Knowledge/ComputerScience/PersistentState.lean) — Reset semantics and separation of durable state

- `Knowledge.ComputerScience.PersistentState.State` — structure, definition_or_model, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.reset` — def, definition_or_model, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.fullReset` — def, definition_or_model, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.reset_preserves_memory` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.reset_idempotent` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.reset_distinct_memory` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.full_reset_collision` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.ComputerScience.PersistentState.NativeResetRecallTarget` — def, open_proposition, MATHLIB, NERVA-HORIZON

### [Knowledge.ComputerScience.EventCausality](lean/Knowledge/ComputerScience/EventCausality.lean) — Event traces, causal prefixes and future blindness

- `Knowledge.ComputerScience.EventCausality.prefix` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.Causal` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.prefixRead` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.prefix_reader_causal` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.causal_no_future` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.constant_reader_causal` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ComputerScience.EventCausality.StreamingEquivalenceTarget` — def, open_proposition, MATHLIB, NERVA-FRAME

### [Knowledge.ComputerScience.CommunicationRounds](lean/Knowledge/ComputerScience/CommunicationRounds.lean) — Finite communication rounds and graph dependence

- `Knowledge.ComputerScience.CommunicationRounds.Within` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.ComputerScience.CommunicationRounds.within_refl` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.ComputerScience.CommunicationRounds.within_monotone_step` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.ComputerScience.CommunicationRounds.extend_path` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.ComputerScience.CommunicationRounds.RoundLocalTarget` — def, open_proposition, MATHLIB, EFFECTOME

### [Knowledge.ComputerScience.BitBudget](lean/Knowledge/ComputerScience/BitBudget.lean) — Finite bit representations and exact reconstruction

- `Knowledge.ComputerScience.BitBudget.Bits` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BitBudget.Exact` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BitBudget.exact_injective` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BitBudget.collision_impossible` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BitBudget.zero_bit_collision` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.BitBudget.CapacityTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.ArtificialIntelligence.MemoryReplayBias](lean/Knowledge/ArtificialIntelligence/MemoryReplayBias.lean) — Replay weighting and distribution shift

- `Knowledge.ArtificialIntelligence.MemoryReplayBias.mixture` — def, definition_or_model, MATHLIB, CLS, SLEEP-HOMEOSTASIS
- `Knowledge.ArtificialIntelligence.MemoryReplayBias.mixture_old` — theorem, proof_draft, MATHLIB, CLS, SLEEP-HOMEOSTASIS
- `Knowledge.ArtificialIntelligence.MemoryReplayBias.mixture_new` — theorem, proof_draft, MATHLIB, CLS, SLEEP-HOMEOSTASIS
- `Knowledge.ArtificialIntelligence.MemoryReplayBias.mixture_shift` — theorem, proof_draft, MATHLIB, CLS, SLEEP-HOMEOSTASIS
- `Knowledge.ArtificialIntelligence.MemoryReplayBias.mixture_between` — theorem, proof_draft, MATHLIB, CLS, SLEEP-HOMEOSTASIS
- `Knowledge.ArtificialIntelligence.MemoryReplayBias.ReplayCoverageTarget` — def, open_proposition, MATHLIB, CLS, SLEEP-HOMEOSTASIS

### [Knowledge.ArtificialIntelligence.TeacherFreePrediction](lean/Knowledge/ArtificialIntelligence/TeacherFreePrediction.lean) — Self-generated targets and local prediction ambiguity

- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.error` — def, definition_or_model, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.update` — def, definition_or_model, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.error_nonnegative` — theorem, proof_draft, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.update_residual` — theorem, proof_draft, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.error_after_update` — theorem, proof_draft, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.update_exact` — theorem, proof_draft, MATHLIB, NERVA-FRAME, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.TeacherFreePrediction.EndogenousTarget` — def, open_proposition, MATHLIB, NERVA-FRAME, CAUSALSTATE

### [Knowledge.ArtificialIntelligence.FeatureInterference](lean/Knowledge/ArtificialIntelligence/FeatureInterference.lean) — Shared feature updates and interference in linear scores

- `Knowledge.ArtificialIntelligence.FeatureInterference.score` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.FeatureInterference.overlap` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.FeatureInterference.update_effect` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.FeatureInterference.orthogonal_update_preserves` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.FeatureInterference.self_overlap` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.FeatureInterference.EmergentOrthogonalityTarget` — def, open_proposition, MATHLIB, PLASTICITY

### [Knowledge.ArtificialIntelligence.TaskFreeSegmentation](lean/Knowledge/ArtificialIntelligence/TaskFreeSegmentation.lean) — Unlabeled change detection and ambiguity

- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.change` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.alarm` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.change_symmetric` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.no_change_no_alarm` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.larger_threshold_fewer_alarms` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.SegmentIdentifiable` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.ArtificialIntelligence.TaskFreeSegmentation.invisible_boundary` — theorem, proof_draft, MATHLIB, NERVA-FRAME

### [Knowledge.Neurobiology.SynapticCascade](lean/Knowledge/Neurobiology/SynapticCascade.lean) — Discrete metaplastic depth and escape thresholds

- `Knowledge.Neurobiology.SynapticCascade.Synapse` — structure, definition_or_model, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.reinforce` — def, definition_or_model, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.oppose` — def, definition_or_model, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.reinforcement_preserves_sign` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.reinforcement_deepens` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.deep_opposition_preserves_sign` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.shallow_opposition_flips` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.oppose_reinforce` — theorem, proof_draft, MATHLIB, CASCADE, BOUNDED-SYNAPSES
- `Knowledge.Neurobiology.SynapticCascade.AdaptiveCascadeTarget` — def, open_proposition, MATHLIB, CASCADE, BOUNDED-SYNAPSES

### [Knowledge.Neurobiology.CriticalPeriod](lean/Knowledge/Neurobiology/CriticalPeriod.lean) — Development-dependent learning gains without permanent freezing

- `Knowledge.Neurobiology.CriticalPeriod.gain` — def, definition_or_model, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.learn` — def, definition_or_model, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.early_gain` — theorem, proof_draft, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.late_gain` — theorem, proof_draft, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.adult_still_plastic` — theorem, proof_draft, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.zero_late_gain_freezes` — theorem, proof_draft, MATHLIB, CRITICAL-PERIOD
- `Knowledge.Neurobiology.CriticalPeriod.EndogenousCriticalPeriodTarget` — def, open_proposition, MATHLIB, CRITICAL-PERIOD

### [Knowledge.Neurobiology.SleepRenormalization](lean/Knowledge/Neurobiology/SleepRenormalization.lean) — Uniform synaptic downscaling and relative versus absolute memory

- `Knowledge.Neurobiology.SleepRenormalization.scale` — def, definition_or_model, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE
- `Knowledge.Neurobiology.SleepRenormalization.downscale_order` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE
- `Knowledge.Neurobiology.SleepRenormalization.downscale_gap` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE
- `Knowledge.Neurobiology.SleepRenormalization.downscale_reduces_positive` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE
- `Knowledge.Neurobiology.SleepRenormalization.uniform_scaling_ratio` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE
- `Knowledge.Neurobiology.SleepRenormalization.SelectiveSleepTarget` — def, open_proposition, MATHLIB, SLEEP-HOMEOSTASIS, ZENKE

### [Knowledge.Neurobiology.TimeCellSequences](lean/Knowledge/Neurobiology/TimeCellSequences.lean) — Temporal basis coding and phase aliasing

- `Knowledge.Neurobiology.TimeCellSequences.response` — def, definition_or_model, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.bank` — def, definition_or_model, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.center_active` — theorem, proof_draft, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.disjoint_fields` — theorem, proof_draft, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.TimingDiscriminable` — def, definition_or_model, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.identical_time_not_discriminable` — theorem, proof_draft, MATHLIB, TIME-CELLS
- `Knowledge.Neurobiology.TimeCellSequences.EmergentTimeBasisTarget` — def, open_proposition, MATHLIB, TIME-CELLS

### [Knowledge.Neurobiology.PolychronousGroups](lean/Knowledge/Neurobiology/PolychronousGroups.lean) — Delay-aligned arrival patterns without synchronous emission

- `Knowledge.Neurobiology.PolychronousGroups.arrival` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.Coincident` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.compensation` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.equal_delay_implies_equal_emit` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.unequal_emission_coincides` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.PatternAligned` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.aligned_common_shift` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.PolychronousGroups.LearnedDelayAssemblyTarget` — def, open_proposition, MATHLIB, POLYCHRONY

### [Knowledge.Neurobiology.PathIntegration](lean/Knowledge/Neurobiology/PathIntegration.lean) — Path accumulation and drift without landmarks

- `Knowledge.Neurobiology.PathIntegration.integrate` — def, definition_or_model, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.integrate_nil` — theorem, proof_draft, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.integrate_append` — theorem, proof_draft, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.integrate_bias` — theorem, proof_draft, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.cancellation` — theorem, proof_draft, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.landmark` — def, definition_or_model, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.landmark_error` — theorem, proof_draft, MATHLIB, PATH-INTEGRATION
- `Knowledge.Neurobiology.PathIntegration.SelfOrganizedNavigationTarget` — def, open_proposition, MATHLIB, PATH-INTEGRATION

### [Knowledge.Neurobiology.SynapticRelease](lean/Knowledge/Neurobiology/SynapticRelease.lean) — Probabilistic vesicle release and expected transmission toy model

- `Knowledge.Neurobiology.SynapticRelease.expectedRelease` — def, definition_or_model, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.releaseVariance` — def, definition_or_model, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.release_variance_nonneg` — theorem, proof_draft, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.no_release` — theorem, proof_draft, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.certain_release` — theorem, proof_draft, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.mean_not_identify_release` — theorem, proof_draft, MATHLIB, STDP
- `Knowledge.Neurobiology.SynapticRelease.ReleasePlasticityTarget` — def, open_proposition, MATHLIB, STDP

### [Knowledge.Neurobiology.BurstCoding](lean/Knowledge/Neurobiology/BurstCoding.lean) — Burst grouping and event-count ambiguity

- `Knowledge.Neurobiology.BurstCoding.spikes` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.groups` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.split_burst_same_spikes` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.split_burst_more_groups` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.burst_count_collision` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.burstDrive` — def, definition_or_model, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.clustered_drive` — theorem, proof_draft, MATHLIB, POLYCHRONY
- `Knowledge.Neurobiology.BurstCoding.BurstSensitiveTarget` — def, open_proposition, MATHLIB, POLYCHRONY

### [Knowledge.Neurobiology.LateralCompetition](lean/Knowledge/Neurobiology/LateralCompetition.lean) — Lateral inhibition, common input and winner preservation

- `Knowledge.Neurobiology.LateralCompetition.compete` — def, definition_or_model, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.LateralCompetition.competition_difference` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.LateralCompetition.winner_preserved` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.LateralCompetition.common_suppression` — theorem, proof_draft, MATHLIB, INHIBITION
- `Knowledge.Neurobiology.LateralCompetition.SoftWinnerTarget` — def, open_proposition, MATHLIB, INHIBITION

### [Knowledge.Neurobiology.SpineTurnover](lean/Knowledge/Neurobiology/SpineTurnover.lean) — Structural turnover and preservation of function

- `Knowledge.Neurobiology.SpineTurnover.total` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Neurobiology.SpineTurnover.transfer` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Neurobiology.SpineTurnover.transfer_conserves` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Neurobiology.SpineTurnover.transfer_nonnegative` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Neurobiology.SpineTurnover.redistribution_can_change_output` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Neurobiology.SpineTurnover.FunctionalTurnoverTarget` — def, open_proposition, MATHLIB, ENGRAM, NERVA-DEFERRED

### [Knowledge.Neurobiology.GlialModulationToy](lean/Knowledge/Neurobiology/GlialModulationToy.lean) — Spatially shared modulation and synapse-specific eligibility

- `Knowledge.Neurobiology.GlialModulationToy.update` — def, definition_or_model, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.GlialModulationToy.inactive_tag_protected` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.GlialModulationToy.shared_modulation_different_tags` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.GlialModulationToy.shared_modulation_not_identical_update` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.GlialModulationToy.LocalModulationTarget` — def, open_proposition, MATHLIB, ELIGIBILITY, NERVA-COUPLING

### [Knowledge.Intelligence.Affordances](lean/Knowledge/Intelligence/Affordances.lean) — Action feasibility, goals and embodiment

- `Knowledge.Intelligence.Affordances.Feasible` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.Affordances.CanReach` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.Affordances.reachable_witness` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.Affordances.no_enabled_no_reach` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.Affordances.enlarge_actions_preserves_reach` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.Affordances.LearnedAffordanceTarget` — def, open_proposition, MATHLIB, LEGG

### [Knowledge.Intelligence.GoalConflict](lean/Knowledge/Intelligence/GoalConflict.lean) — Incompatible goals and state-dependent action selection

- `Knowledge.Intelligence.GoalConflict.Satisfiable` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.GoalConflict.Compatible` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.GoalConflict.compatible_individually` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.GoalConflict.opposite_goals_incompatible` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.GoalConflict.individual_not_joint` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.GoalConflict.EndogenousGoalSelectionTarget` — def, open_proposition, MATHLIB, LEGG

### [Knowledge.Intelligence.Analogy](lean/Knowledge/Intelligence/Analogy.lean) — Relational structure preservation and transfer

- `Knowledge.Intelligence.Analogy.Preserves` — def, definition_or_model, MATHLIB, CHOLLET
- `Knowledge.Intelligence.Analogy.Reflects` — def, definition_or_model, MATHLIB, CHOLLET
- `Knowledge.Intelligence.Analogy.compose_preserves` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.Analogy.analogy_equivalence` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.Analogy.analogy_retrieval` — def, definition_or_model, MATHLIB, CHOLLET
- `Knowledge.Intelligence.Analogy.NovelAnalogyTarget` — def, open_proposition, MATHLIB, CHOLLET

### [Knowledge.Consciousness.TemporalBinding](lean/Knowledge/Consciousness/TemporalBinding.lean) — Operational binding of jointly represented contents

- `Knowledge.Consciousness.TemporalBinding.Available` — def, definition_or_model, MATHLIB, GNWT, RPT, TIME-CELLS
- `Knowledge.Consciousness.TemporalBinding.Joint` — def, definition_or_model, MATHLIB, GNWT, RPT, TIME-CELLS
- `Knowledge.Consciousness.TemporalBinding.joint_individual` — theorem, proof_draft, MATHLIB, GNWT, RPT, TIME-CELLS
- `Knowledge.Consciousness.TemporalBinding.joint_symm` — theorem, proof_draft, MATHLIB, GNWT, RPT, TIME-CELLS
- `Knowledge.Consciousness.TemporalBinding.separate_not_joint` — theorem, proof_draft, MATHLIB, GNWT, RPT, TIME-CELLS
- `Knowledge.Consciousness.TemporalBinding.BindingTarget` — def, open_proposition, MATHLIB, GNWT, RPT, TIME-CELLS

### [Knowledge.Consciousness.StateReportEquivalence](lean/Knowledge/Consciousness/StateReportEquivalence.lean) — Limitations of a finite report interface

- `Knowledge.Consciousness.StateReportEquivalence.ReportEquivalent` — def, definition_or_model, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.StateReportEquivalence.Determines` — def, definition_or_model, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.StateReportEquivalence.report_collision_refutes` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.StateReportEquivalence.injective_determines` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.StateReportEquivalence.InterventionSensitiveTarget` — def, open_proposition, MATHLIB, AI-CONSCIOUSNESS, COGITATE

### [Knowledge.Consciousness.PerturbationPropagation](lean/Knowledge/Consciousness/PerturbationPropagation.lean) — Perturbational reach distinct from integration and experience

- `Knowledge.Consciousness.PerturbationPropagation.affected` — def, definition_or_model, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.affected_self` — theorem, proof_draft, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.affected_member` — theorem, proof_draft, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.affected_symm` — theorem, proof_draft, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.Broadcast` — def, definition_or_model, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.copy_broadcast` — theorem, proof_draft, MATHLIB, PCI, IIT
- `Knowledge.Consciousness.PerturbationPropagation.PerturbationRichnessTarget` — def, open_proposition, MATHLIB, PCI, IIT

### [Knowledge.Emergence.SymmetryBreakingNoise](lean/Knowledge/Emergence/SymmetryBreakingNoise.lean) — Deterministic symmetry and symmetry-breaking perturbations

- `Knowledge.Emergence.SymmetryBreakingNoise.symmetric` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.SymmetryBreakingNoise.pairUpdate` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.SymmetryBreakingNoise.symmetric_preserved` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.SymmetryBreakingNoise.asymmetric_input_breaks` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.SymmetryBreakingNoise.AmplifiesDifference` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.SymmetryBreakingNoise.StableAsymmetryTarget` — def, open_proposition, MATHLIB, NERVA-FRAME

### [Knowledge.Emergence.SynchronizationLimits](lean/Knowledge/Emergence/SynchronizationLimits.lean) — Synchronization can destroy state differentiation

- `Knowledge.Emergence.SynchronizationLimits.Sync` — def, definition_or_model, MATHLIB, POLYCHRONY, IIT
- `Knowledge.Emergence.SynchronizationLimits.Differentiated` — def, definition_or_model, MATHLIB, POLYCHRONY, IIT
- `Knowledge.Emergence.SynchronizationLimits.sync_not_differentiated` — theorem, proof_draft, MATHLIB, POLYCHRONY, IIT
- `Knowledge.Emergence.SynchronizationLimits.broadcast_sync` — theorem, proof_draft, MATHLIB, POLYCHRONY, IIT
- `Knowledge.Emergence.SynchronizationLimits.sync_preserved_by_common_map` — theorem, proof_draft, MATHLIB, POLYCHRONY, IIT
- `Knowledge.Emergence.SynchronizationLimits.PhaseCodeTarget` — def, open_proposition, MATHLIB, POLYCHRONY, IIT

### [Knowledge.Emergence.MacroscopicClosure](lean/Knowledge/Emergence/MacroscopicClosure.lean) — Exact macro dynamics require a closed observation partition

- `Knowledge.Emergence.MacroscopicClosure.Closed` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.MacroscopicClosure.Realizes` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.MacroscopicClosure.realization_implies_closure` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.MacroscopicClosure.nonclosed_no_macro` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Emergence.MacroscopicClosure.ApproximateClosureTarget` — def, open_proposition, MATHLIB, NERVA-FRAME

### [Knowledge.CrossDomain.ObservationMemoryBridge](lean/Knowledge/CrossDomain/ObservationMemoryBridge.lean) — Observation refinement, memory reset and local learnability

- `Knowledge.CrossDomain.ObservationMemoryBridge.durable_readout_sufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-HORIZON
- `Knowledge.CrossDomain.ObservationMemoryBridge.reset_preserves_sufficient_target` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-HORIZON
- `Knowledge.CrossDomain.ObservationMemoryBridge.volatile_only_cannot_distinguish_reset` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-HORIZON
- `Knowledge.CrossDomain.ObservationMemoryBridge.ReadableDurableMemoryTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING, NERVA-HORIZON

### [Knowledge.CrossDomain.TemporalLocalityBridge](lean/Knowledge/CrossDomain/TemporalLocalityBridge.lean) — Timing ambiguity in local observations and causal access

- `Knowledge.CrossDomain.TemporalLocalityBridge.emitOnly` — def, definition_or_model, MATHLIB, POLYCHRONY, NERVA-COUPLING
- `Knowledge.CrossDomain.TemporalLocalityBridge.arrive` — def, definition_or_model, MATHLIB, POLYCHRONY, NERVA-COUPLING
- `Knowledge.CrossDomain.TemporalLocalityBridge.emission_not_sufficient_for_arrival` — theorem, proof_draft, MATHLIB, POLYCHRONY, NERVA-COUPLING
- `Knowledge.CrossDomain.TemporalLocalityBridge.pair_sufficient_for_arrival` — theorem, proof_draft, MATHLIB, POLYCHRONY, NERVA-COUPLING
- `Knowledge.CrossDomain.TemporalLocalityBridge.ArrivalSensitivePlasticityTarget` — def, open_proposition, MATHLIB, POLYCHRONY, NERVA-COUPLING

### [Knowledge.CrossDomain.CascadeRetentionBridge](lean/Knowledge/CrossDomain/CascadeRetentionBridge.lean) — Metaplastic depth and the distinction between resistance and learning

- `Knowledge.CrossDomain.CascadeRetentionBridge.repeatedOppose` — def, definition_or_model, MATHLIB, CASCADE, NERVA-HORIZON
- `Knowledge.CrossDomain.CascadeRetentionBridge.repeated_depth_protection` — theorem, proof_draft, MATHLIB, CASCADE, NERVA-HORIZON
- `Knowledge.CrossDomain.CascadeRetentionBridge.ContinualCascadeTarget` — def, open_proposition, MATHLIB, CASCADE, NERVA-HORIZON

### [Knowledge.CrossDomain.CausalInteractionBridge](lean/Knowledge/CrossDomain/CausalInteractionBridge.lean) — Interaction is evidence against additive separability, not consciousness

- `Knowledge.CrossDomain.CausalInteractionBridge.AdditiveSeparable` — def, definition_or_model, MATHLIB, EFFECTOME, IIT
- `Knowledge.CrossDomain.CausalInteractionBridge.separation_zero_interaction` — theorem, proof_draft, MATHLIB, EFFECTOME, IIT
- `Knowledge.CrossDomain.CausalInteractionBridge.nonzero_refutes_additive` — theorem, proof_draft, MATHLIB, EFFECTOME, IIT
- `Knowledge.CrossDomain.CausalInteractionBridge.CausalInterventionModelTarget` — def, open_proposition, MATHLIB, EFFECTOME, IIT

### [Knowledge.CrossDomain.ScalingRecallBridge](lean/Knowledge/CrossDomain/ScalingRecallBridge.lean) — Preserved weight order does not imply preserved thresholded readout

- `Knowledge.CrossDomain.ScalingRecallBridge.fires` — def, definition_or_model, MATHLIB, SLEEP-HOMEOSTASIS, NERVA-DEFERRED
- `Knowledge.CrossDomain.ScalingRecallBridge.positive_order_not_recall` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, NERVA-DEFERRED
- `Knowledge.CrossDomain.ScalingRecallBridge.threshold_rescaled_preserves` — theorem, proof_draft, MATHLIB, SLEEP-HOMEOSTASIS, NERVA-DEFERRED
- `Knowledge.CrossDomain.ScalingRecallBridge.JointHomeostasisRecallTarget` — def, open_proposition, MATHLIB, SLEEP-HOMEOSTASIS, NERVA-DEFERRED

### [Knowledge.CrossDomain.FeatureMemoryBridge](lean/Knowledge/CrossDomain/FeatureMemoryBridge.lean) — Interference bounds and allocation in distributed memory

- `Knowledge.CrossDomain.FeatureMemoryBridge.bounded_overlap_bounded_interference` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-COUPLING
- `Knowledge.CrossDomain.FeatureMemoryBridge.overlapping_positive_update_changes_old` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-COUPLING
- `Knowledge.CrossDomain.FeatureMemoryBridge.SelectiveFeatureAllocationTarget` — def, open_proposition, MATHLIB, PLASTICITY, NERVA-COUPLING

### [Knowledge.CrossDomain.NativeRecallDiagnostic](lean/Knowledge/CrossDomain/NativeRecallDiagnostic.lean) — Necessary conditions for native recall and diagnostic separation

- `Knowledge.CrossDomain.NativeRecallDiagnostic.Probe` — structure, definition_or_model, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX
- `Knowledge.CrossDomain.NativeRecallDiagnostic.Pass` — def, definition_or_model, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX
- `Knowledge.CrossDomain.NativeRecallDiagnostic.pass_requires_target_positive` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX
- `Knowledge.CrossDomain.NativeRecallDiagnostic.silent_target_fails` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX
- `Knowledge.CrossDomain.NativeRecallDiagnostic.pass_implies_smaller_margin` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX
- `Knowledge.CrossDomain.NativeRecallDiagnostic.ForcedPathDiagnosticTarget` — def, open_proposition, MATHLIB, NERVA-DEFERRED, NERVA-RATEFIX

### [Knowledge.Counterexamples.TemporalAndRateAliasing](lean/Knowledge/Counterexamples/TemporalAndRateAliasing.lean) — Rate counts fail to identify temporal responses

- `Knowledge.Counterexamples.TemporalAndRateAliasing.count` — def, definition_or_model, MATHLIB, POLYCHRONY, TIME-CELLS
- `Knowledge.Counterexamples.TemporalAndRateAliasing.early` — def, definition_or_model, MATHLIB, POLYCHRONY, TIME-CELLS
- `Knowledge.Counterexamples.TemporalAndRateAliasing.same_count_different_first` — theorem, proof_draft, MATHLIB, POLYCHRONY, TIME-CELLS
- `Knowledge.Counterexamples.TemporalAndRateAliasing.rate_not_sufficient` — theorem, proof_draft, MATHLIB, POLYCHRONY, TIME-CELLS
- `Knowledge.Counterexamples.TemporalAndRateAliasing.rateInvariant` — def, definition_or_model, MATHLIB, POLYCHRONY, TIME-CELLS

### [Knowledge.Counterexamples.AccessAndControl](lean/Knowledge/Counterexamples/AccessAndControl.lean) — Access to observations does not imply ability to act

- `Knowledge.Counterexamples.AccessAndControl.fullyObserved` — def, definition_or_model, MATHLIB, LEGG, GNWT
- `Knowledge.Counterexamples.AccessAndControl.goalReachable` — def, definition_or_model, MATHLIB, LEGG, GNWT
- `Knowledge.Counterexamples.AccessAndControl.observed_uncontrollable` — theorem, proof_draft, MATHLIB, LEGG, GNWT
- `Knowledge.Counterexamples.AccessAndControl.AccessDoesNotImplyAgencyClaim` — def, open_proposition, MATHLIB, LEGG, GNWT

### [Knowledge.Counterexamples.PreservationAndPlasticity](lean/Knowledge/Counterexamples/PreservationAndPlasticity.lean) — Perfect preservation can prevent acquisition

- `Knowledge.Counterexamples.PreservationAndPlasticity.Frozen` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.Counterexamples.PreservationAndPlasticity.Acquires` — def, definition_or_model, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.Counterexamples.PreservationAndPlasticity.frozen_no_acquisition` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.Counterexamples.PreservationAndPlasticity.identity_frozen` — theorem, proof_draft, MATHLIB, PLASTICITY, NERVA-HORIZON
- `Knowledge.Counterexamples.PreservationAndPlasticity.ProtectedSubsetTarget` — def, open_proposition, MATHLIB, PLASTICITY, NERVA-HORIZON

### [Knowledge.OpenProblems.UnifiedDynamicsAgenda](lean/Knowledge/OpenProblems/UnifiedDynamicsAgenda.lean) — Mechanism-independent next goals, no proof claims

- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.NativeMemoryAfterResetProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.LearnedTimingWithoutClockProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.JointPlasticityProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.FunctionalStructuralTurnoverProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.EndogenousDevelopmentProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.RobustNativeSequenceProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS
- `Knowledge.OpenProblems.UnifiedDynamicsAgenda.TheoryDiscriminationProblem` — def, open_proposition, MATHLIB, NERVA-HORIZON, NERVA-COUPLING, CASCADE, TIME-CELLS

## Ergänzungen v0.6

### [Knowledge.Foundations.BehavioralQuotients](lean/Knowledge/Foundations/BehavioralQuotients.lean) — Predictive equivalence under all finite continuations

- `Knowledge.Foundations.BehavioralQuotients.run` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.Equivalent` — def, definition_or_model, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.equivalent_refl` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.equivalent_symm` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.equivalent_trans` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.step_respects_equivalence` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.equivalent_same_readout` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.Foundations.BehavioralQuotients.MinimalPredictiveStateTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME

### [Knowledge.Foundations.StateTransport](lean/Knowledge/Foundations/StateTransport.lean) — Semiconjugacy and transport of invariant properties

- `Knowledge.Foundations.StateTransport.Simulation` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.StateTransport.simulation_comp` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.StateTransport.fiber_preserved` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.StateTransport.transport_invariant` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.StateTransport.FaithfulRefinementTarget` — def, open_proposition, MATHLIB, NERVA-FRAME

### [Knowledge.Mathematics.DiscountedSequences](lean/Knowledge/Mathematics/DiscountedSequences.lean) — Discounted finite occupancy and truncation identities

- `Knowledge.Mathematics.DiscountedSequences.discounted` — def, definition_or_model, MATHLIB, SUCCESSOR
- `Knowledge.Mathematics.DiscountedSequences.discounted_cons` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.Mathematics.DiscountedSequences.discounted_append` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.Mathematics.DiscountedSequences.discounted_zero` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.Mathematics.DiscountedSequences.discounted_nonnegative` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.Mathematics.DiscountedSequences.TailToleranceTarget` — def, open_proposition, MATHLIB, SUCCESSOR

### [Knowledge.Mathematics.DetailedBalance](lean/Knowledge/Mathematics/DetailedBalance.lean) — Two-state stochastic sampling, stationary flows and mixing

- `Knowledge.Mathematics.DetailedBalance.advance` — def, definition_or_model, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.Balanced` — def, definition_or_model, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.balanced_fixed` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.fixed_balanced` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.difference_mode` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.stationary_formula` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.bounds` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Mathematics.DetailedBalance.MixingTarget` — def, open_proposition, MATHLIB, SYNAPTIC-SAMPLING

### [Knowledge.Mathematics.FiniteChannelErrors](lean/Knowledge/Mathematics/FiniteChannelErrors.lean) — Binary channel composition and reliability decay

- `Knowledge.Mathematics.FiniteChannelErrors.composeError` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.reliability` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.reliability_multiplies` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.noiseless_identity` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.fair_noise_erases` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.compose_comm` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.compose_assoc` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.FiniteChannelErrors.ReliableTransmissionTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.Mathematics.ProperScoring](lean/Knowledge/Mathematics/ProperScoring.lean) — Squared prediction loss and conditional mean optimality

- `Knowledge.Mathematics.ProperScoring.binaryLoss` — def, definition_or_model, MATHLIB, PREDINFO
- `Knowledge.Mathematics.ProperScoring.loss_decomposition` — theorem, proof_draft, MATHLIB, PREDINFO
- `Knowledge.Mathematics.ProperScoring.true_probability_minimizes` — theorem, proof_draft, MATHLIB, PREDINFO
- `Knowledge.Mathematics.ProperScoring.loss_gap` — theorem, proof_draft, MATHLIB, PREDINFO
- `Knowledge.Mathematics.ProperScoring.equal_loss_iff` — theorem, proof_draft, MATHLIB, PREDINFO
- `Knowledge.Mathematics.ProperScoring.CalibrationToleranceTarget` — def, open_proposition, MATHLIB, PREDINFO

### [Knowledge.Mathematics.DiscreteFlux](lean/Knowledge/Mathematics/DiscreteFlux.lean) — Conservative transfers and dissipative flux on two compartments

- `Knowledge.Mathematics.DiscreteFlux.transfer` — def, definition_or_model, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.total` — def, definition_or_model, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.transfer_conserves` — theorem, proof_draft, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.positive_transfer_bounds` — theorem, proof_draft, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.diffusive_difference` — theorem, proof_draft, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.leak_reduces_total` — theorem, proof_draft, MATHLIB, BENNA
- `Knowledge.Mathematics.DiscreteFlux.ConservativeMemoryTarget` — def, open_proposition, MATHLIB, BENNA

### [Knowledge.Mathematics.ThresholdMargins](lean/Knowledge/Mathematics/ThresholdMargins.lean) — Perturbation tolerance of binary decision boundaries

- `Knowledge.Mathematics.ThresholdMargins.decision` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.Mathematics.ThresholdMargins.positive_margin_stable` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Mathematics.ThresholdMargins.negative_margin_stable` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Mathematics.ThresholdMargins.threshold_shift_equiv` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Mathematics.ThresholdMargins.no_margin_flip` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.Mathematics.ThresholdMargins.UniformDecisionMarginTarget` — def, open_proposition, MATHLIB, NERVA-CORE

### [Knowledge.Mathematics.CompetingModes](lean/Knowledge/Mathematics/CompetingModes.lean) — Mode-specific input and retention in a linear system

- `Knowledge.Mathematics.CompetingModes.update` — def, definition_or_model, MATHLIB, NERVA-HORIZON
- `Knowledge.Mathematics.CompetingModes.common_mode` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.Mathematics.CompetingModes.differential_mode` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.Mathematics.CompetingModes.common_input_preserves_difference` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.Mathematics.CompetingModes.opposing_inputs_preserve_sum` — theorem, proof_draft, MATHLIB, NERVA-HORIZON
- `Knowledge.Mathematics.CompetingModes.SelectiveControlTarget` — def, open_proposition, MATHLIB, NERVA-HORIZON

### [Knowledge.ComputerScience.PathBudgets](lean/Knowledge/ComputerScience/PathBudgets.lean) — Weighted causal paths, adding shortcuts and resource costs

- `Knowledge.ComputerScience.PathBudgets.pathCost` — def, definition_or_model, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.two_vertices` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.three_vertices` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.shortcut_improves` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.EdgeFeasible` — def, definition_or_model, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.infeasible_edge_breaks_path` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.ComputerScience.PathBudgets.BudgetedRouteTarget` — def, open_proposition, MATHLIB, SMALL-WORLD, EFFECTOME

### [Knowledge.ComputerScience.TraceMonoids](lean/Knowledge/ComputerScience/TraceMonoids.lean) — Independent event updates and schedule commutation

- `Knowledge.ComputerScience.TraceMonoids.applyEvents` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.Independent` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.independent_symm` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.adjacent_swap` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.apply_append` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.swap_inside` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.TraceMonoids.OrderIndependentRuntimeTarget` — def, open_proposition, MATHLIB, NERVA-CORE

### [Knowledge.ComputerScience.IncrementalSummaries](lean/Knowledge/ComputerScience/IncrementalSummaries.lean) — Sufficient streaming summaries and mergeability

- `Knowledge.ComputerScience.IncrementalSummaries.Mergeable` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.IncrementalSummaries.Sufficient` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.IncrementalSummaries.mergeable_collision_persists` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.IncrementalSummaries.sufficient_collision` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.IncrementalSummaries.merge_associative_on_images` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.IncrementalSummaries.BoundedExactStreamingTarget` — def, open_proposition, MATHLIB, SHANNON

### [Knowledge.ArtificialIntelligence.SuccessorFeatures](lean/Knowledge/ArtificialIntelligence/SuccessorFeatures.lean) — Finite successor features, linear reward transfer and error

- `Knowledge.ArtificialIntelligence.SuccessorFeatures.value` — def, definition_or_model, MATHLIB, SUCCESSOR
- `Knowledge.ArtificialIntelligence.SuccessorFeatures.reward_linearity` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.ArtificialIntelligence.SuccessorFeatures.occupancy_linearity` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.ArtificialIntelligence.SuccessorFeatures.identical_successors_transfer` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.ArtificialIntelligence.SuccessorFeatures.zero_reward` — theorem, proof_draft, MATHLIB, SUCCESSOR
- `Knowledge.ArtificialIntelligence.SuccessorFeatures.RewardIndependentAcquisitionTarget` — def, open_proposition, MATHLIB, SUCCESSOR

### [Knowledge.ArtificialIntelligence.PredictionAmbiguity](lean/Knowledge/ArtificialIntelligence/PredictionAmbiguity.lean) — Hidden future classes and irreversible representation aliasing

- `Knowledge.ArtificialIntelligence.PredictionAmbiguity.PredictivelySufficient` — def, definition_or_model, MATHLIB, PREDINFO, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.PredictionAmbiguity.collision_impossible` — theorem, proof_draft, MATHLIB, PREDINFO, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.PredictionAmbiguity.refinement_preserves_sufficiency` — theorem, proof_draft, MATHLIB, PREDINFO, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.PredictionAmbiguity.injective_encoding_sufficient` — theorem, proof_draft, MATHLIB, PREDINFO, CAUSALSTATE
- `Knowledge.ArtificialIntelligence.PredictionAmbiguity.MinimalPredictiveEncodingTarget` — def, open_proposition, MATHLIB, PREDINFO, CAUSALSTATE

### [Knowledge.ArtificialIntelligence.SparseCompetition](lean/Knowledge/ArtificialIntelligence/SparseCompetition.lean) — Sparse winner selection and separation of score order

- `Knowledge.ArtificialIntelligence.SparseCompetition.Winner` — def, definition_or_model, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.StrictWinner` — def, definition_or_model, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.strict_unique` — theorem, proof_draft, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.strict_is_winner` — theorem, proof_draft, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.shift_invariant` — theorem, proof_draft, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.positive_scale_invariant` — theorem, proof_draft, MATHLIB, INFOMORPHIC, INHIBITION
- `Knowledge.ArtificialIntelligence.SparseCompetition.EmergentWinnerAllocationTarget` — def, open_proposition, MATHLIB, INFOMORPHIC, INHIBITION

### [Knowledge.ArtificialIntelligence.LocalCreditNoise](lean/Knowledge/ArtificialIntelligence/LocalCreditNoise.lean) — Local credit estimation with additive noise and bias

- `Knowledge.ArtificialIntelligence.LocalCreditNoise.estimate` — def, definition_or_model, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.update` — def, definition_or_model, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.update_error` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.eligibility_zero` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.canceling_noise` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.bias_accumulates_pair` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-RATEFIX
- `Knowledge.ArtificialIntelligence.LocalCreditNoise.UnbiasedLocalCreditTarget` — def, open_proposition, MATHLIB, ELIGIBILITY, NERVA-RATEFIX

### [Knowledge.Neurobiology.CompensatingConductances](lean/Knowledge/Neurobiology/CompensatingConductances.lean) — Degenerate conductance configurations and robustness

- `Knowledge.Neurobiology.CompensatingConductances.drive` — def, definition_or_model, MATHLIB, COMPENSATION
- `Knowledge.Neurobiology.CompensatingConductances.compensated` — def, definition_or_model, MATHLIB, COMPENSATION
- `Knowledge.Neurobiology.CompensatingConductances.compensation_preserves_drive` — theorem, proof_draft, MATHLIB, COMPENSATION
- `Knowledge.Neurobiology.CompensatingConductances.compensation_distinct` — theorem, proof_draft, MATHLIB, COMPENSATION
- `Knowledge.Neurobiology.CompensatingConductances.changed_context_exposes` — theorem, proof_draft, MATHLIB, COMPENSATION
- `Knowledge.Neurobiology.CompensatingConductances.PhysicalCompensationTarget` — def, open_proposition, MATHLIB, COMPENSATION

### [Knowledge.Neurobiology.SynapticSamplingToy](lean/Knowledge/Neurobiology/SynapticSamplingToy.lean) — Minimal local two-state sampling rule, not a reconstruction of Bayesian plasticity

- `Knowledge.Neurobiology.SynapticSamplingToy.Rates` — structure, definition_or_model, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.LocalRatesValid` — def, definition_or_model, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.occupancyStep` — def, definition_or_model, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.balanced_occupancy` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.valid_occupancy` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.symmetric_half_fixed` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING
- `Knowledge.Neurobiology.SynapticSamplingToy.PosteriorMatchingTarget` — def, open_proposition, MATHLIB, SYNAPTIC-SAMPLING

### [Knowledge.Neurobiology.DendriticBranchIsolation](lean/Knowledge/Neurobiology/DendriticBranchIsolation.lean) — Branch-specific updates and cross-branch coupling

- `Knowledge.Neurobiology.DendriticBranchIsolation.branchUpdate` — def, definition_or_model, MATHLIB, DENDRITES, NERVA-COUPLING
- `Knowledge.Neurobiology.DendriticBranchIsolation.cross_branch_difference` — theorem, proof_draft, MATHLIB, DENDRITES, NERVA-COUPLING
- `Knowledge.Neurobiology.DendriticBranchIsolation.zero_coupling_independent` — theorem, proof_draft, MATHLIB, DENDRITES, NERVA-COUPLING
- `Knowledge.Neurobiology.DendriticBranchIsolation.active_coupling_detectable` — theorem, proof_draft, MATHLIB, DENDRITES, NERVA-COUPLING
- `Knowledge.Neurobiology.DendriticBranchIsolation.inactive_pre_blocks_coupling` — theorem, proof_draft, MATHLIB, DENDRITES, NERVA-COUPLING
- `Knowledge.Neurobiology.DendriticBranchIsolation.ContextSelectiveBranchTarget` — def, open_proposition, MATHLIB, DENDRITES, NERVA-COUPLING

### [Knowledge.Neurobiology.ReceptorSaturation](lean/Knowledge/Neurobiology/ReceptorSaturation.lean) — Saturating response and incremental gain of a receptor toy model

- `Knowledge.Neurobiology.ReceptorSaturation.response` — def, definition_or_model, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.ReceptorSaturation.zero_concentration` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.ReceptorSaturation.half_saturation` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.ReceptorSaturation.bounded_response` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.ReceptorSaturation.incremental_gain` — theorem, proof_draft, MATHLIB, DENDRITES
- `Knowledge.Neurobiology.ReceptorSaturation.UnsaturatedOperatingTarget` — def, open_proposition, MATHLIB, DENDRITES

### [Knowledge.Neurobiology.ResourceRecovery](lean/Knowledge/Neurobiology/ResourceRecovery.lean) — Vesicle-like depletion and recovery equilibrium

- `Knowledge.Neurobiology.ResourceRecovery.release` — def, definition_or_model, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.recover` — def, definition_or_model, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.cycle` — def, definition_or_model, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.cycle_affine` — theorem, proof_draft, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.cycle_difference` — theorem, proof_draft, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.no_release_full_fixed` — theorem, proof_draft, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.complete_recovery` — theorem, proof_draft, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.cycle_fixed_formula` — theorem, proof_draft, MATHLIB, SHORTTERM
- `Knowledge.Neurobiology.ResourceRecovery.ResourceOperatingTarget` — def, open_proposition, MATHLIB, SHORTTERM

### [Knowledge.Neurobiology.DelayedFeedback](lean/Knowledge/Neurobiology/DelayedFeedback.lean) — Feedback delay and alternating error modes

- `Knowledge.Neurobiology.DelayedFeedback.step` — def, definition_or_model, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.DelayedFeedback.first_step` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.DelayedFeedback.second_step` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.DelayedFeedback.identical_current_different_past` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.DelayedFeedback.zero_gain_freezes` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.DelayedFeedback.DelayedStabilityTarget` — def, open_proposition, MATHLIB, ZENKE, COMPENSATION

### [Knowledge.Neurobiology.CompetitiveNormalization](lean/Knowledge/Neurobiology/CompetitiveNormalization.lean) — Common resource normalization and coupled synaptic changes

- `Knowledge.Neurobiology.CompetitiveNormalization.normalize` — def, definition_or_model, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.Neurobiology.CompetitiveNormalization.total_budget` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.Neurobiology.CompetitiveNormalization.cross_product_ratio` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.Neurobiology.CompetitiveNormalization.zero_stays_zero` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.Neurobiology.CompetitiveNormalization.competitor_effect` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.Neurobiology.CompetitiveNormalization.IndependentBudgetTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING, NERVA-CORE

### [Knowledge.Neurobiology.AxonalReliability](lean/Knowledge/Neurobiology/AxonalReliability.lean) — Independent binary transmission errors along axonal stages

- `Knowledge.Neurobiology.AxonalReliability.pathError` — def, definition_or_model, MATHLIB, SHANNON, CONNECTOME
- `Knowledge.Neurobiology.AxonalReliability.path_reliability` — theorem, proof_draft, MATHLIB, SHANNON, CONNECTOME
- `Knowledge.Neurobiology.AxonalReliability.fair_middle_erases` — theorem, proof_draft, MATHLIB, SHANNON, CONNECTOME
- `Knowledge.Neurobiology.AxonalReliability.no_noise_chain` — theorem, proof_draft, MATHLIB, SHANNON, CONNECTOME
- `Knowledge.Neurobiology.AxonalReliability.IndependentNoisePathTarget` — def, open_proposition, MATHLIB, SHANNON, CONNECTOME

### [Knowledge.Neurobiology.CoincidenceWithJitter](lean/Knowledge/Neurobiology/CoincidenceWithJitter.lean) — Coincidence detection under arrival jitter

- `Knowledge.Neurobiology.CoincidenceWithJitter.Coincident` — def, definition_or_model, MATHLIB, POLYCHRONY, STDP
- `Knowledge.Neurobiology.CoincidenceWithJitter.jitter_bound` — theorem, proof_draft, MATHLIB, POLYCHRONY, STDP
- `Knowledge.Neurobiology.CoincidenceWithJitter.robust_coincidence` — theorem, proof_draft, MATHLIB, POLYCHRONY, STDP
- `Knowledge.Neurobiology.CoincidenceWithJitter.shared_jitter_invariant` — theorem, proof_draft, MATHLIB, POLYCHRONY, STDP
- `Knowledge.Neurobiology.CoincidenceWithJitter.TimingToleranceTarget` — def, open_proposition, MATHLIB, POLYCHRONY, STDP

### [Knowledge.Neurobiology.EngramAllocation](lean/Knowledge/Neurobiology/EngramAllocation.lean) — Threshold-based excitability allocation and its confounds

- `Knowledge.Neurobiology.EngramAllocation.score` — def, definition_or_model, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.Allocated` — def, definition_or_model, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.compensation_invariant` — theorem, proof_draft, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.excitability_monotone` — theorem, proof_draft, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.inhibition_blocks` — theorem, proof_draft, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.input_excitability_alias` — theorem, proof_draft, MATHLIB, ENGRAM, COMPENSATION
- `Knowledge.Neurobiology.EngramAllocation.ExperienceSpecificAllocationTarget` — def, open_proposition, MATHLIB, ENGRAM, COMPENSATION

### [Knowledge.Neurobiology.EligibilityReactivation](lean/Knowledge/Neurobiology/EligibilityReactivation.lean) — Reactivation changes decayed traces without implying learned semantics

- `Knowledge.Neurobiology.EligibilityReactivation.step` — def, definition_or_model, MATHLIB, ELIGIBILITY, REPLAY
- `Knowledge.Neurobiology.EligibilityReactivation.two_steps` — theorem, proof_draft, MATHLIB, ELIGIBILITY, REPLAY
- `Knowledge.Neurobiology.EligibilityReactivation.replay_order_effect` — theorem, proof_draft, MATHLIB, ELIGIBILITY, REPLAY
- `Knowledge.Neurobiology.EligibilityReactivation.zero_trace_no_spontaneous_recovery` — theorem, proof_draft, MATHLIB, ELIGIBILITY, REPLAY
- `Knowledge.Neurobiology.EligibilityReactivation.cue_restores_threshold` — theorem, proof_draft, MATHLIB, ELIGIBILITY, REPLAY
- `Knowledge.Neurobiology.EligibilityReactivation.SelectiveReplayTarget` — def, open_proposition, MATHLIB, ELIGIBILITY, REPLAY

### [Knowledge.Intelligence.CounterfactualDistinguishability](lean/Knowledge/Intelligence/CounterfactualDistinguishability.lean) — Action-dependent observation can resolve passive ambiguity

- `Knowledge.Intelligence.CounterfactualDistinguishability.PassiveAlias` — def, definition_or_model, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.CounterfactualDistinguishability.DistinguishingAction` — def, definition_or_model, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.CounterfactualDistinguishability.no_action_distinguishes` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.CounterfactualDistinguishability.passive_policy_cannot_disambiguate` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.CounterfactualDistinguishability.active_observation_separates` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.CounterfactualDistinguishability.AutonomousDisambiguationTarget` — def, open_proposition, MATHLIB, CHOLLET, LEGG

### [Knowledge.Intelligence.SubgoalComposition](lean/Knowledge/Intelligence/SubgoalComposition.lean) — Composable skills and transfer under invariant interfaces

- `Knowledge.Intelligence.SubgoalComposition.Achieves` — def, definition_or_model, MATHLIB, CHOLLET
- `Knowledge.Intelligence.SubgoalComposition.compose_skills` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.SubgoalComposition.strengthen_precondition` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.SubgoalComposition.weaken_postcondition` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.SubgoalComposition.preserved_subgoal` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.SubgoalComposition.EmergentSkillCompositionTarget` — def, open_proposition, MATHLIB, CHOLLET

### [Knowledge.Intelligence.EpistemicActions](lean/Knowledge/Intelligence/EpistemicActions.lean) — Cost-sensitive information gathering with explicit utility assumptions

- `Knowledge.Intelligence.EpistemicActions.netGain` — def, definition_or_model, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.EpistemicActions.worthwhile_iff` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.EpistemicActions.zero_information_costly` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.EpistemicActions.two_stage_telescopes` — theorem, proof_draft, MATHLIB, CHOLLET, LEGG
- `Knowledge.Intelligence.EpistemicActions.EndogenousExplorationTarget` — def, open_proposition, MATHLIB, CHOLLET, LEGG

### [Knowledge.Consciousness.InterfaceInvariance](lean/Knowledge/Consciousness/InterfaceInvariance.lean) — Limits of inferring internal properties from identical reports

- `Knowledge.Consciousness.InterfaceInvariance.ReportDetermines` — def, definition_or_model, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.InterfaceInvariance.opposite_properties_block_report` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.InterfaceInvariance.constant_property_reportable` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.InterfaceInvariance.report_refinement` — theorem, proof_draft, MATHLIB, AI-CONSCIOUSNESS, COGITATE
- `Knowledge.Consciousness.InterfaceInvariance.ExperienceReportabilityProblem` — def, open_proposition, MATHLIB, AI-CONSCIOUSNESS, COGITATE

### [Knowledge.Consciousness.PartitionInteractionWitness](lean/Knowledge/Consciousness/PartitionInteractionWitness.lean) — Functional interaction across a partition, not integrated information itself

- `Knowledge.Consciousness.PartitionInteractionWitness.mixedDifference` — def, definition_or_model, MATHLIB, IIT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.PartitionInteractionWitness.AdditiveAcrossCut` — def, definition_or_model, MATHLIB, IIT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.PartitionInteractionWitness.additive_zero_mixed` — theorem, proof_draft, MATHLIB, IIT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.PartitionInteractionWitness.interaction_refutes_additivity` — theorem, proof_draft, MATHLIB, IIT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.PartitionInteractionWitness.multiplicative_mixed` — theorem, proof_draft, MATHLIB, IIT, AI-CONSCIOUSNESS
- `Knowledge.Consciousness.PartitionInteractionWitness.CrossCutIntegrationProxyTarget` — def, open_proposition, MATHLIB, IIT, AI-CONSCIOUSNESS

### [Knowledge.Consciousness.GlobalBroadcastCapacity](lean/Knowledge/Consciousness/GlobalBroadcastCapacity.lean) — Finite exact broadcast capacity and selective access

- `Knowledge.Consciousness.GlobalBroadcastCapacity.ExactBroadcast` — def, definition_or_model, MATHLIB, GNWT, SHANNON
- `Knowledge.Consciousness.GlobalBroadcastCapacity.exact_broadcast_injective` — theorem, proof_draft, MATHLIB, GNWT, SHANNON
- `Knowledge.Consciousness.GlobalBroadcastCapacity.broadcast_cardinality` — theorem, proof_draft, MATHLIB, GNWT, SHANNON
- `Knowledge.Consciousness.GlobalBroadcastCapacity.insufficient_capacity` — theorem, proof_draft, MATHLIB, GNWT, SHANNON
- `Knowledge.Consciousness.GlobalBroadcastCapacity.SelectiveGlobalAccessTarget` — def, open_proposition, MATHLIB, GNWT, SHANNON

### [Knowledge.Emergence.ConservativeConsensus](lean/Knowledge/Emergence/ConservativeConsensus.lean) — Conservative two-agent consensus with external disturbance

- `Knowledge.Emergence.ConservativeConsensus.mix` — def, definition_or_model, MATHLIB, SMALL-WORLD, COMPENSATION
- `Knowledge.Emergence.ConservativeConsensus.sum_preserved` — theorem, proof_draft, MATHLIB, SMALL-WORLD, COMPENSATION
- `Knowledge.Emergence.ConservativeConsensus.disagreement_multiplier` — theorem, proof_draft, MATHLIB, SMALL-WORLD, COMPENSATION
- `Knowledge.Emergence.ConservativeConsensus.half_mix_consensus` — theorem, proof_draft, MATHLIB, SMALL-WORLD, COMPENSATION
- `Knowledge.Emergence.ConservativeConsensus.equal_state_fixed` — theorem, proof_draft, MATHLIB, SMALL-WORLD, COMPENSATION
- `Knowledge.Emergence.ConservativeConsensus.ConsensusWithMemoryTarget` — def, open_proposition, MATHLIB, SMALL-WORLD, COMPENSATION

### [Knowledge.Emergence.ThresholdRecruitment](lean/Knowledge/Emergence/ThresholdRecruitment.lean) — Cooperative recruitment from individually insufficient inputs

- `Knowledge.Emergence.ThresholdRecruitment.Recruited` — def, definition_or_model, MATHLIB, AVALANCHES, INHIBITION
- `Knowledge.Emergence.ThresholdRecruitment.Cooperative` — def, definition_or_model, MATHLIB, AVALANCHES, INHIBITION
- `Knowledge.Emergence.ThresholdRecruitment.cooperative_example` — theorem, proof_draft, MATHLIB, AVALANCHES, INHIBITION
- `Knowledge.Emergence.ThresholdRecruitment.cooperation_requires_positive` — theorem, proof_draft, MATHLIB, AVALANCHES, INHIBITION
- `Knowledge.Emergence.ThresholdRecruitment.stronger_baseline_recruits` — theorem, proof_draft, MATHLIB, AVALANCHES, INHIBITION
- `Knowledge.Emergence.ThresholdRecruitment.ContextualRecruitmentTarget` — def, open_proposition, MATHLIB, AVALANCHES, INHIBITION

### [Knowledge.Emergence.RedundantFunctionalRoutes](lean/Knowledge/Emergence/RedundantFunctionalRoutes.lean) — Parallel routes and failure under shared dependencies

- `Knowledge.Emergence.RedundantFunctionalRoutes.Available` — def, definition_or_model, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.Emergence.RedundantFunctionalRoutes.survives_first_failure` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.Emergence.RedundantFunctionalRoutes.both_failed` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.Emergence.RedundantFunctionalRoutes.shared_bottleneck` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.Emergence.RedundantFunctionalRoutes.bottleneck_failure` — theorem, proof_draft, MATHLIB, SMALL-WORLD, EFFECTOME
- `Knowledge.Emergence.RedundantFunctionalRoutes.FaultTolerantRouteTarget` — def, open_proposition, MATHLIB, SMALL-WORLD, EFFECTOME

### [Knowledge.CrossDomain.PredictiveStateTransport](lean/Knowledge/CrossDomain/PredictiveStateTransport.lean) — Bridge from state simulation to predictive equivalence

- `Knowledge.CrossDomain.PredictiveStateTransport.run_simulation` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.CrossDomain.PredictiveStateTransport.quotient_collision_predictive` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.CrossDomain.PredictiveStateTransport.quotient_preserves_all_outputs` — theorem, proof_draft, MATHLIB, CAUSALSTATE, NERVA-FRAME
- `Knowledge.CrossDomain.PredictiveStateTransport.LearningSafeAbstractionTarget` — def, open_proposition, MATHLIB, CAUSALSTATE, NERVA-FRAME

### [Knowledge.CrossDomain.LocalNoiseAndRecall](lean/Knowledge/CrossDomain/LocalNoiseAndRecall.lean) — Bridge from binary transmission reliability to native discrimination

- `Knowledge.CrossDomain.LocalNoiseAndRecall.NativeBinaryRecall` — def, definition_or_model, MATHLIB, SHANNON, NERVA-DEFERRED
- `Knowledge.CrossDomain.LocalNoiseAndRecall.fair_middle_blocks_recall` — theorem, proof_draft, MATHLIB, SHANNON, NERVA-DEFERRED
- `Knowledge.CrossDomain.LocalNoiseAndRecall.path_recall_requires_product` — theorem, proof_draft, MATHLIB, SHANNON, NERVA-DEFERRED
- `Knowledge.CrossDomain.LocalNoiseAndRecall.perfect_path_passes` — theorem, proof_draft, MATHLIB, SHANNON, NERVA-DEFERRED
- `Knowledge.CrossDomain.LocalNoiseAndRecall.EffectivePathDiagnosticTarget` — def, open_proposition, MATHLIB, SHANNON, NERVA-DEFERRED

### [Knowledge.CrossDomain.CompensationIdentifiability](lean/Knowledge/CrossDomain/CompensationIdentifiability.lean) — Observational degeneracy and intervention-based disambiguation

- `Knowledge.CrossDomain.CompensationIdentifiability.observe` — def, definition_or_model, MATHLIB, COMPENSATION, EFFECTOME
- `Knowledge.CrossDomain.CompensationIdentifiability.baseline_collision` — theorem, proof_draft, MATHLIB, COMPENSATION, EFFECTOME
- `Knowledge.CrossDomain.CompensationIdentifiability.baseline_cannot_recover_conductance` — theorem, proof_draft, MATHLIB, COMPENSATION, EFFECTOME
- `Knowledge.CrossDomain.CompensationIdentifiability.intervention_separates` — theorem, proof_draft, MATHLIB, COMPENSATION, EFFECTOME
- `Knowledge.CrossDomain.CompensationIdentifiability.CausalConductanceRecoveryTarget` — def, open_proposition, MATHLIB, COMPENSATION, EFFECTOME

### [Knowledge.CrossDomain.BudgetCouplingWitness](lean/Knowledge/CrossDomain/BudgetCouplingWitness.lean) — Local update information versus normalization-induced coupling

- `Knowledge.CrossDomain.BudgetCouplingWitness.localWeight` — def, definition_or_model, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.CrossDomain.BudgetCouplingWitness.globalUpdate` — def, definition_or_model, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.CrossDomain.BudgetCouplingWitness.same_weight_different_update` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.CrossDomain.BudgetCouplingWitness.weight_only_insufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.CrossDomain.BudgetCouplingWitness.denominator_sufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, NERVA-CORE
- `Knowledge.CrossDomain.BudgetCouplingWitness.LocalBudgetApproximationTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING, NERVA-CORE

### [Knowledge.CrossDomain.BranchInformationBridge](lean/Knowledge/CrossDomain/BranchInformationBridge.lean) — Necessary and sufficient local observations in a branch coupling toy

- `Knowledge.CrossDomain.BranchInformationBridge.observe` — def, definition_or_model, MATHLIB, NERVA-COUPLING, DENDRITES
- `Knowledge.CrossDomain.BranchInformationBridge.desired` — def, definition_or_model, MATHLIB, NERVA-COUPLING, DENDRITES
- `Knowledge.CrossDomain.BranchInformationBridge.independent_branch_sufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, DENDRITES
- `Knowledge.CrossDomain.BranchInformationBridge.hidden_branch_insufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, DENDRITES
- `Knowledge.CrossDomain.BranchInformationBridge.branch_pair_sufficient` — theorem, proof_draft, MATHLIB, NERVA-COUPLING, DENDRITES
- `Knowledge.CrossDomain.BranchInformationBridge.EndogenousBranchIsolationTarget` — def, open_proposition, MATHLIB, NERVA-COUPLING, DENDRITES

### [Knowledge.CrossDomain.TimingMarginBridge](lean/Knowledge/CrossDomain/TimingMarginBridge.lean) — Timing jitter and causal threshold robustness

- `Knowledge.CrossDomain.TimingMarginBridge.uniform_jitter_tolerance` — theorem, proof_draft, MATHLIB, POLYCHRONY, NERVA-CORE
- `Knowledge.CrossDomain.TimingMarginBridge.common_clock_shift_never_changes_decision` — theorem, proof_draft, MATHLIB, POLYCHRONY, NERVA-CORE
- `Knowledge.CrossDomain.TimingMarginBridge.exact_boundary_not_robust` — theorem, proof_draft, MATHLIB, POLYCHRONY, NERVA-CORE
- `Knowledge.CrossDomain.TimingMarginBridge.TemporalSeparationTarget` — def, open_proposition, MATHLIB, POLYCHRONY, NERVA-CORE

### [Knowledge.CrossDomain.PredictionCalibrationBridge](lean/Knowledge/CrossDomain/PredictionCalibrationBridge.lean) — Prediction loss separates irreducible uncertainty from model error

- `Knowledge.CrossDomain.PredictionCalibrationBridge.IrreducibleLoss` — def, definition_or_model, MATHLIB, PREDINFO, NERVA-FRAME
- `Knowledge.CrossDomain.PredictionCalibrationBridge.irreducible_lower_bound` — theorem, proof_draft, MATHLIB, PREDINFO, NERVA-FRAME
- `Knowledge.CrossDomain.PredictionCalibrationBridge.uncertainty_half` — theorem, proof_draft, MATHLIB, PREDINFO, NERVA-FRAME
- `Knowledge.CrossDomain.PredictionCalibrationBridge.improvement_iff_closer` — theorem, proof_draft, MATHLIB, PREDINFO, NERVA-FRAME
- `Knowledge.CrossDomain.PredictionCalibrationBridge.InternallyCalibratedTarget` — def, open_proposition, MATHLIB, PREDINFO, NERVA-FRAME

### [Knowledge.CrossDomain.BroadcastAndPrediction](lean/Knowledge/CrossDomain/BroadcastAndPrediction.lean) — Capacity bound for a globally accessible predictive state

- `Knowledge.CrossDomain.BroadcastAndPrediction.exact_future_broadcast_capacity` — theorem, proof_draft, MATHLIB, GNWT, SHANNON, CAUSALSTATE
- `Knowledge.CrossDomain.BroadcastAndPrediction.insufficient_future_states` — theorem, proof_draft, MATHLIB, GNWT, SHANNON, CAUSALSTATE
- `Knowledge.CrossDomain.BroadcastAndPrediction.SelectivePredictionAccessTarget` — def, open_proposition, MATHLIB, GNWT, SHANNON, CAUSALSTATE

### [Knowledge.Counterexamples.StationarityVsLearning](lean/Knowledge/Counterexamples/StationarityVsLearning.lean) — Stationarity need not imply useful acquisition or correct sampling

- `Knowledge.Counterexamples.StationarityVsLearning.zero_rates_every_state_stationary` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING, PLASTICITY
- `Knowledge.Counterexamples.StationarityVsLearning.distinct_stationary_states` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING, PLASTICITY
- `Knowledge.Counterexamples.StationarityVsLearning.balanced_not_mixing` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING, PLASTICITY
- `Knowledge.Counterexamples.StationarityVsLearning.nonzero_rates_wrong_target` — theorem, proof_draft, MATHLIB, SYNAPTIC-SAMPLING, PLASTICITY

### [Knowledge.Counterexamples.SameReadoutDifferentMechanism](lean/Knowledge/Counterexamples/SameReadoutDifferentMechanism.lean) — Functional agreement can hide distinct mechanisms

- `Knowledge.Counterexamples.SameReadoutDifferentMechanism.distinct_parameters_same_baseline` — theorem, proof_draft, MATHLIB, COMPENSATION, NERVA-COUPLING
- `Knowledge.Counterexamples.SameReadoutDifferentMechanism.changed_context_disagrees` — theorem, proof_draft, MATHLIB, COMPENSATION, NERVA-COUPLING
- `Knowledge.Counterexamples.SameReadoutDifferentMechanism.equal_rate_not_equal_resource` — theorem, proof_draft, MATHLIB, COMPENSATION, NERVA-COUPLING

### [Knowledge.Counterexamples.PredictionAndAccessLimits](lean/Knowledge/Counterexamples/PredictionAndAccessLimits.lean) — High accuracy does not establish predictive sufficiency or cross-cut integration

- `Knowledge.Counterexamples.PredictionAndAccessLimits.constant_code_cannot_recover_bit` — theorem, proof_draft, MATHLIB, CAUSALSTATE, AI-CONSCIOUSNESS
- `Knowledge.Counterexamples.PredictionAndAccessLimits.additive_can_vary_both_inputs` — theorem, proof_draft, MATHLIB, CAUSALSTATE, AI-CONSCIOUSNESS
- `Knowledge.Counterexamples.PredictionAndAccessLimits.nonlinear_interaction_not_evidence_of_recurrence` — theorem, proof_draft, MATHLIB, CAUSALSTATE, AI-CONSCIOUSNESS

### [Knowledge.OpenProblems.UnifiedInformationAgenda](lean/Knowledge/OpenProblems/UnifiedInformationAgenda.lean) — Formal open goals for endogenous causal learning, not axioms

- `Knowledge.OpenProblems.UnifiedInformationAgenda.EndogenousContextConstructionProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING
- `Knowledge.OpenProblems.UnifiedInformationAgenda.SelectiveConservationProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING
- `Knowledge.OpenProblems.UnifiedInformationAgenda.RobustLocalLearningProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING
- `Knowledge.OpenProblems.UnifiedInformationAgenda.EmergentAllocationProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING
- `Knowledge.OpenProblems.UnifiedInformationAgenda.PredictiveMemoryTradeoffProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING
- `Knowledge.OpenProblems.UnifiedInformationAgenda.InternalProxyDiscriminationProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, NERVA-COUPLING, PREDINFO, SYNAPTIC-SAMPLING


## Neue Module v0.7

- [`Knowledge.Foundations.InterventionAlgebra`](lean/Knowledge/Foundations/InterventionAlgebra.lean) — Composition and commutation of interventions (MATHLIB, EFFECTOME)
- [`Knowledge.Foundations.ReachableInvariants`](lean/Knowledge/Foundations/ReachableInvariants.lean) — Invariant preservation under arbitrary finite input histories (MATHLIB, NERVA-FRAME)
- [`Knowledge.Mathematics.ConvolutionMemory`](lean/Knowledge/Mathematics/ConvolutionMemory.lean) — Finite impulse response and superposition (MATHLIB, FADING)
- [`Knowledge.Mathematics.NonNormalTransient`](lean/Knowledge/Mathematics/NonNormalTransient.lean) — Triangular linear dynamics can amplify despite vanishing eigenmodes (MATHLIB, FEEDMEM)
- [`Knowledge.Mathematics.ProjectionGeometry`](lean/Knowledge/Mathematics/ProjectionGeometry.lean) — Orthogonal residuals and least squares in one dimension (MATHLIB, OJA)
- [`Knowledge.Mathematics.TwoStateMarkovMixing`](lean/Knowledge/Mathematics/TwoStateMarkovMixing.lean) — Exact mixing rate for a binary Markov transition (MATHLIB, SHANNON)
- [`Knowledge.Mathematics.RobustAggregation`](lean/Knowledge/Mathematics/RobustAggregation.lean) — Weighted aggregation and worst case error (MATHLIB, DEGENERACY)
- [`Knowledge.Mathematics.InformationInteractions`](lean/Knowledge/Mathematics/InformationInteractions.lean) — Binary synergy and additive interaction contrasts (MATHLIB, INFOMORPHIC)
- [`Knowledge.ComputerScience.DistributedSnapshot`](lean/Knowledge/ComputerScience/DistributedSnapshot.lean) — Consistent local state snapshots and hidden dependencies (MATHLIB, NERVA-CORE)
- [`Knowledge.ComputerScience.StreamingWindows`](lean/Knowledge/ComputerScience/StreamingWindows.lean) — Information loss under fixed trailing windows (MATHLIB, FADING)
- [`Knowledge.ComputerScience.FiniteStateCollision`](lean/Knowledge/ComputerScience/FiniteStateCollision.lean) — Deterministic compression and future indistinguishability (MATHLIB, SHANNON)
- [`Knowledge.ArtificialIntelligence.OjaScalar`](lean/Knowledge/ArtificialIntelligence/OjaScalar.lean) — Scalar Oja-rule dynamics and equilibria (MATHLIB, OJA)
- [`Knowledge.ArtificialIntelligence.ContextualReadout`](lean/Knowledge/ArtificialIntelligence/ContextualReadout.lean) — Context-dependent feature selection and readout collisions (MATHLIB, MIXED-SELECTIVITY)
- [`Knowledge.ArtificialIntelligence.OrthogonalUpdates`](lean/Knowledge/ArtificialIntelligence/OrthogonalUpdates.lean) — Sequential learning with exact orthogonal protection (MATHLIB, PLASTICITY)
- [`Knowledge.ArtificialIntelligence.RelevantCompression`](lean/Knowledge/ArtificialIntelligence/RelevantCompression.lean) — Task-relevant compression without full history reconstruction (MATHLIB, BOTTLENECK)
- [`Knowledge.Neurobiology.SynapticWorkingMemory`](lean/Knowledge/Neurobiology/SynapticWorkingMemory.lean) — Facilitation as a latent state for transient recall (MATHLIB, SYNAPTIC-WM, SHORTTERM)
- [`Knowledge.Neurobiology.MixedSelectivity`](lean/Knowledge/Neurobiology/MixedSelectivity.lean) — Additive versus conjunctive neural tuning (MATHLIB, MIXED-SELECTIVITY)
- [`Knowledge.Neurobiology.PopulationCode`](lean/Knowledge/Neurobiology/PopulationCode.lean) — Two-channel population coding and common mode rejection (MATHLIB, MIXED-SELECTIVITY)
- [`Knowledge.Neurobiology.OscillatoryGating`](lean/Knowledge/Neurobiology/OscillatoryGating.lean) — Periodic gates and timing dependent transmission (MATHLIB, OSCILLATIONS)
- [`Knowledge.Neurobiology.DivisiveInhibition`](lean/Knowledge/Neurobiology/DivisiveInhibition.lean) — Response compression and inhibitory gain control (MATHLIB, INHIBITION, ZENKE)
- [`Knowledge.Neurobiology.CalciumThresholdToy`](lean/Knowledge/Neurobiology/CalciumThresholdToy.lean) — Two-threshold plasticity with a neutral interval (MATHLIB, STDP, DENDRITES)
- [`Knowledge.Neurobiology.EligibilityInterference`](lean/Knowledge/Neurobiology/EligibilityInterference.lean) — Eligibility traces and delayed nonspecific modulation (MATHLIB, ELIGIBILITY, NERVA-COUPLING)
- [`Knowledge.Neurobiology.WeightTurnover`](lean/Knowledge/Neurobiology/WeightTurnover.lean) — Structural turnover and preservation by replacement (MATHLIB, ENGRAM, NERVA-HORIZON)
- [`Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation`](lean/Knowledge/Neurobiology/IntrinsicHomeostaticAdaptation.lean) — Feedback adaptation of baseline excitability (MATHLIB, ZENKE, COMPENSATION)
- [`Knowledge.Neurobiology.SpikePairMatching`](lean/Knowledge/Neurobiology/SpikePairMatching.lean) — One-to-one versus nearest-event temporal credit assignment (MATHLIB, STDP, NERVA-RATEFIX)
- [`Knowledge.Neurobiology.ConductanceReversal`](lean/Knowledge/Neurobiology/ConductanceReversal.lean) — Reversal potentials and sign-dependent synaptic effects (MATHLIB, DENDRITES, INHIBITION)
- [`Knowledge.Intelligence.ContextualPolicies`](lean/Knowledge/Intelligence/ContextualPolicies.lean) — Policy conflicts under indistinguishable contexts (MATHLIB, CHOLLET)
- [`Knowledge.Intelligence.ValueOfInformation`](lean/Knowledge/Intelligence/ValueOfInformation.lean) — Decision error under partial information, two alternatives (MATHLIB, LEGG)
- [`Knowledge.Intelligence.CounterfactualActions`](lean/Knowledge/Intelligence/CounterfactualActions.lean) — Distinguishing actual behavior and possible consequences (MATHLIB, EFFECTOME, LEGG)
- [`Knowledge.Consciousness.TemporalAccessWindows`](lean/Knowledge/Consciousness/TemporalAccessWindows.lean) — Temporal persistence of accessible contents, not phenomenal experience (MATHLIB, GNWT, RPT)
- [`Knowledge.Consciousness.AccessVersusStorage`](lean/Knowledge/Consciousness/AccessVersusStorage.lean) — Global accessibility differs from mere stored information (MATHLIB, GNWT, MEMTRACE)
- [`Knowledge.Consciousness.FeedbackDiscrimination`](lean/Knowledge/Consciousness/FeedbackDiscrimination.lean) — Feedback edges versus causal effectiveness (MATHLIB, RPT, IIT)
- [`Knowledge.Emergence.MeanFieldThreshold`](lean/Knowledge/Emergence/MeanFieldThreshold.lean) — Collective activation from subthreshold components (MATHLIB, AVALANCHES)
- [`Knowledge.Emergence.DistributedParity`](lean/Knowledge/Emergence/DistributedParity.lean) — Collective information absent from either component alone (MATHLIB, INFOMORPHIC)
- [`Knowledge.Emergence.QuorumRobustness`](lean/Knowledge/Emergence/QuorumRobustness.lean) — Threshold aggregation under bounded component failures (MATHLIB, SMALL-WORLD)
- [`Knowledge.CrossDomain.DistributedReadoutBridge`](lean/Knowledge/CrossDomain/DistributedReadoutBridge.lean) — Population readout cancels common noise but scalar total loses the stimulus (MATHLIB, MIXED-SELECTIVITY, NERVA-FRAME)
- [`Knowledge.CrossDomain.LatentMemoryCueBridge`](lean/Knowledge/CrossDomain/LatentMemoryCueBridge.lean) — A silent synaptic state may become discriminable under an intervention (MATHLIB, SYNAPTIC-WM, NERVA-DEFERRED)
- [`Knowledge.CrossDomain.TimingGateBridge`](lean/Knowledge/CrossDomain/TimingGateBridge.lean) — Identical transmission counts do not guarantee identical gated arrival (MATHLIB, OSCILLATIONS, NERVA-CORE)
- [`Knowledge.CrossDomain.ConsolidationTurnoverBridge`](lean/Knowledge/CrossDomain/ConsolidationTurnoverBridge.lean) — Conservation of total weight is not conservation of a selective readout (MATHLIB, ENGRAM, NERVA-HORIZON)
- [`Knowledge.CrossDomain.EligibilityModulationBridge`](lean/Knowledge/CrossDomain/EligibilityModulationBridge.lean) — A shared modulator cannot select between identical nonzero eligibility traces (MATHLIB, ELIGIBILITY, NERVA-COUPLING)
- [`Knowledge.CrossDomain.CompressionAndLocalLearning`](lean/Knowledge/CrossDomain/CompressionAndLocalLearning.lean) — Task sufficiency rather than full reconstruction determines local realizability (MATHLIB, BOTTLENECK, NERVA-COUPLING)
- [`Knowledge.CrossDomain.MixedInteractionBridge`](lean/Knowledge/CrossDomain/MixedInteractionBridge.lean) — A mixed-selectivity unit realizes nonadditive response contrast (MATHLIB, MIXED-SELECTIVITY, INFOMORPHIC)
- [`Knowledge.CrossDomain.RobustAssemblyBridge`](lean/Knowledge/CrossDomain/RobustAssemblyBridge.lean) — Assembly threshold margin and single-component failure (MATHLIB, ENGRAM, NERVA-DEFERRED)
- [`Knowledge.Counterexamples.HiddenInformationWitnesses`](lean/Knowledge/Counterexamples/HiddenInformationWitnesses.lean) — Concrete counterexamples to scalar readout and perfect reconstruction proxies (MATHLIB, NERVA-FRAME)
- [`Knowledge.Counterexamples.FunctionalMetricLimits`](lean/Knowledge/Counterexamples/FunctionalMetricLimits.lean) — Improved activity metric need not improve selective recall (MATHLIB, NERVA-DEFERRED)
- [`Knowledge.OpenProblems.DistributedCognitionAgenda`](lean/Knowledge/OpenProblems/DistributedCognitionAgenda.lean) — Open targets for combining distributed memory, adaptation and access (MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM)

## Neue Deklarationen v0.7

- `Knowledge.Foundations.InterventionAlgebra.Commutes` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionAlgebra.Idempotent` — def, definition_or_model, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionAlgebra.commute_symm` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionAlgebra.commuting_idempotents` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.InterventionAlgebra.commute_observable` — theorem, proof_draft, MATHLIB, EFFECTOME
- `Knowledge.Foundations.ReachableInvariants.evolve` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.ReachableInvariants.Closed` — def, definition_or_model, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.ReachableInvariants.preserves` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.ReachableInvariants.closed_intersection` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Foundations.ReachableInvariants.no_escape` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Mathematics.ConvolutionMemory.filter` — def, definition_or_model, MATHLIB, FADING
- `Knowledge.Mathematics.ConvolutionMemory.additive` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.Mathematics.ConvolutionMemory.homogeneous` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.Mathematics.ConvolutionMemory.zero_kernel` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.Mathematics.ConvolutionMemory.InvisibleDirection` — def, definition_or_model, MATHLIB, FADING
- `Knowledge.Mathematics.ConvolutionMemory.invisible_perturbation` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.Mathematics.NonNormalTransient.step` — def, definition_or_model, MATHLIB, FEEDMEM
- `Knowledge.Mathematics.NonNormalTransient.energy` — def, definition_or_model, MATHLIB, FEEDMEM
- `Knowledge.Mathematics.NonNormalTransient.initial_amplification` — theorem, proof_draft, MATHLIB, FEEDMEM
- `Knowledge.Mathematics.NonNormalTransient.nilpotent_two_steps` — theorem, proof_draft, MATHLIB, FEEDMEM
- `Knowledge.Mathematics.NonNormalTransient.stable_but_transient` — theorem, proof_draft, MATHLIB, FEEDMEM
- `Knowledge.Mathematics.ProjectionGeometry.dot` — def, definition_or_model, MATHLIB, OJA
- `Knowledge.Mathematics.ProjectionGeometry.normSq` — def, definition_or_model, MATHLIB, OJA
- `Knowledge.Mathematics.ProjectionGeometry.residual` — def, definition_or_model, MATHLIB, OJA
- `Knowledge.Mathematics.ProjectionGeometry.residual_expansion` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.Mathematics.ProjectionGeometry.unit_projection_orthogonal` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.Mathematics.ProjectionGeometry.unit_least_squares` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.Mathematics.TwoStateMarkovMixing.next` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.Mathematics.TwoStateMarkovMixing.difference` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.TwoStateMarkovMixing.stationary` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.TwoStateMarkovMixing.preserves_interval` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.TwoStateMarkovMixing.complete_mixing` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.Mathematics.RobustAggregation.combine` — def, definition_or_model, MATHLIB, DEGENERACY
- `Knowledge.Mathematics.RobustAggregation.constant_preserved` — theorem, proof_draft, MATHLIB, DEGENERACY
- `Knowledge.Mathematics.RobustAggregation.convex_bounds` — theorem, proof_draft, MATHLIB, DEGENERACY
- `Knowledge.Mathematics.RobustAggregation.opposing_noise_cancels` — theorem, proof_draft, MATHLIB, DEGENERACY
- `Knowledge.Mathematics.RobustAggregation.common_noise_survives` — theorem, proof_draft, MATHLIB, DEGENERACY
- `Knowledge.Mathematics.InformationInteractions.interaction` — def, definition_or_model, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.additive_zero` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.bilinear_interaction` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.nonzero_excludes_additive` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.xor` — def, definition_or_model, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.xor_balanced_first` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Mathematics.InformationInteractions.xor_balanced_second` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.ComputerScience.DistributedSnapshot.snapshot` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.DistributedSnapshot.Recoverable` — def, definition_or_model, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.DistributedSnapshot.recovery_implies_injective` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.DistributedSnapshot.snapshot_collision` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.DistributedSnapshot.exact_snapshot` — theorem, proof_draft, MATHLIB, NERVA-CORE
- `Knowledge.ComputerScience.StreamingWindows.window` — def, definition_or_model, MATHLIB, FADING
- `Knowledge.ComputerScience.StreamingWindows.zero_window` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.ComputerScience.StreamingWindows.single_suffix` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.ComputerScience.StreamingWindows.different_histories_same_window` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.ComputerScience.StreamingWindows.WindowSufficient` — def, definition_or_model, MATHLIB, FADING
- `Knowledge.ComputerScience.StreamingWindows.window_limit` — theorem, proof_draft, MATHLIB, FADING
- `Knowledge.ComputerScience.FiniteStateCollision.update` — def, definition_or_model, MATHLIB, SHANNON
- `Knowledge.ComputerScience.FiniteStateCollision.identical_future` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.FiniteStateCollision.history_collision_persists` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ComputerScience.FiniteStateCollision.lossless_requires_injective` — theorem, proof_draft, MATHLIB, SHANNON
- `Knowledge.ArtificialIntelligence.OjaScalar.output` — def, definition_or_model, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.delta` — def, definition_or_model, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.factored_delta` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.zero_fixed` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.unit_fixed` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.inner_positive` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.outer_negative` — theorem, proof_draft, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.OjaScalar.VectorConvergenceProblem` — def, open_proposition, MATHLIB, OJA
- `Knowledge.ArtificialIntelligence.ContextualReadout.readout` — def, definition_or_model, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.ArtificialIntelligence.ContextualReadout.select_left` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.ArtificialIntelligence.ContextualReadout.select_right` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.ArtificialIntelligence.ContextualReadout.context_needed` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.ArtificialIntelligence.ContextualReadout.ContextTransferTarget` — def, open_proposition, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.dot` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.update` — def, definition_or_model, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.readout_change` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.protected` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.update_commutes` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.OrthogonalUpdates.self_gain` — theorem, proof_draft, MATHLIB, PLASTICITY
- `Knowledge.ArtificialIntelligence.RelevantCompression.Sufficient` — def, definition_or_model, MATHLIB, BOTTLENECK
- `Knowledge.ArtificialIntelligence.RelevantCompression.sufficient_collision` — theorem, proof_draft, MATHLIB, BOTTLENECK
- `Knowledge.ArtificialIntelligence.RelevantCompression.joint_sufficient` — theorem, proof_draft, MATHLIB, BOTTLENECK
- `Knowledge.ArtificialIntelligence.RelevantCompression.task_sufficiency_not_injective` — theorem, proof_draft, MATHLIB, BOTTLENECK
- `Knowledge.Neurobiology.SynapticWorkingMemory.decay` — def, definition_or_model, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.recall` — def, definition_or_model, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.no_cue_silent` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.cue_reveals` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.decay_difference` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.baseline_fixed` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.SynapticWorkingMemory.LatentMemoryTarget` — def, open_proposition, MATHLIB, SYNAPTIC-WM, SHORTTERM
- `Knowledge.Neurobiology.MixedSelectivity.tuning` — def, definition_or_model, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.MixedSelectivity.baseline` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.MixedSelectivity.contextual_gain` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.MixedSelectivity.mixed_difference` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.MixedSelectivity.selective_reversal` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.encode` — def, definition_or_model, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.difference` — def, definition_or_model, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.total` — def, definition_or_model, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.differential_signal` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.total_signal_free` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.common_noise_rejected` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.PopulationCode.no_gain_no_code` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY
- `Knowledge.Neurobiology.OscillatoryGating.gate` — def, definition_or_model, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.OscillatoryGating.periodic` — theorem, proof_draft, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.OscillatoryGating.closed_zero_width` — theorem, proof_draft, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.OscillatoryGating.always_open` — theorem, proof_draft, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.OscillatoryGating.arrival` — def, definition_or_model, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.OscillatoryGating.delay_cycle_invariant` — theorem, proof_draft, MATHLIB, OSCILLATIONS
- `Knowledge.Neurobiology.DivisiveInhibition.response` — noncomputable def, definition_or_model, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.DivisiveInhibition.positive_denominator` — theorem, proof_draft, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.DivisiveInhibition.zero_input` — theorem, proof_draft, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.DivisiveInhibition.positive_response` — theorem, proof_draft, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.DivisiveInhibition.stronger_inhibition` — theorem, proof_draft, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.DivisiveInhibition.preserve_order` — theorem, proof_draft, MATHLIB, INHIBITION, ZENKE
- `Knowledge.Neurobiology.CalciumThresholdToy.plasticity` — def, definition_or_model, MATHLIB, STDP, DENDRITES
- `Knowledge.Neurobiology.CalciumThresholdToy.below_threshold` — theorem, proof_draft, MATHLIB, STDP, DENDRITES
- `Knowledge.Neurobiology.CalciumThresholdToy.depression_band` — theorem, proof_draft, MATHLIB, STDP, DENDRITES
- `Knowledge.Neurobiology.CalciumThresholdToy.potentiation_band` — theorem, proof_draft, MATHLIB, STDP, DENDRITES
- `Knowledge.Neurobiology.CalciumThresholdToy.LocalThresholdAdaptationTarget` — def, open_proposition, MATHLIB, STDP, DENDRITES
- `Knowledge.Neurobiology.EligibilityInterference.trace` — def, definition_or_model, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.EligibilityInterference.update` — def, definition_or_model, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.EligibilityInterference.inactive_tag_protected` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.EligibilityInterference.no_modulator` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.EligibilityInterference.residual_crosstalk` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.EligibilityInterference.relative_update` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.Neurobiology.WeightTurnover.replace` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.WeightTurnover.mass` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.WeightTurnover.conserved_total` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.WeightTurnover.full_transfer` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.WeightTurnover.nonnegative_transfer` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.WeightTurnover.FunctionalTurnoverTarget` — def, open_proposition, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.activity` — def, definition_or_model, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.step` — def, definition_or_model, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.target_fixed` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.error_step` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.exact_correction` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.IntrinsicHomeostaticAdaptation.changed_input_residual` — theorem, proof_draft, MATHLIB, ZENKE, COMPENSATION
- `Knowledge.Neurobiology.SpikePairMatching.delay` — def, definition_or_model, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.inWindow` — def, definition_or_model, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.causal_order` — theorem, proof_draft, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.translation_invariant` — theorem, proof_draft, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.distinct_pairs_same_delay` — theorem, proof_draft, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.UniquePartner` — def, definition_or_model, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.SpikePairMatching.shared_partner_violates_unique` — theorem, proof_draft, MATHLIB, STDP, NERVA-RATEFIX
- `Knowledge.Neurobiology.ConductanceReversal.current` — def, definition_or_model, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Neurobiology.ConductanceReversal.at_reversal` — theorem, proof_draft, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Neurobiology.ConductanceReversal.depolarizing` — theorem, proof_draft, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Neurobiology.ConductanceReversal.hyperpolarizing` — theorem, proof_draft, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Neurobiology.ConductanceReversal.conductance_sum` — theorem, proof_draft, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Neurobiology.ConductanceReversal.voltage_change` — theorem, proof_draft, MATHLIB, DENDRITES, INHIBITION
- `Knowledge.Intelligence.ContextualPolicies.Implements` — def, definition_or_model, MATHLIB, CHOLLET
- `Knowledge.Intelligence.ContextualPolicies.conflicting_contexts` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.ContextualPolicies.more_context_preserves_policy` — theorem, proof_draft, MATHLIB, CHOLLET
- `Knowledge.Intelligence.ContextualPolicies.AdaptiveContextTarget` — def, open_proposition, MATHLIB, CHOLLET
- `Knowledge.Intelligence.ValueOfInformation.utility` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.ValueOfInformation.perfect_information_bound` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.ValueOfInformation.symmetric_uncertainty` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.ValueOfInformation.perfect_information_gain` — theorem, proof_draft, MATHLIB, LEGG
- `Knowledge.Intelligence.ValueOfInformation.CostEffectiveQuery` — def, definition_or_model, MATHLIB, LEGG
- `Knowledge.Intelligence.CounterfactualActions.EquivalentOn` — def, definition_or_model, MATHLIB, EFFECTOME, LEGG
- `Knowledge.Intelligence.CounterfactualActions.EquivalentAll` — def, definition_or_model, MATHLIB, EFFECTOME, LEGG
- `Knowledge.Intelligence.CounterfactualActions.all_implies_on` — theorem, proof_draft, MATHLIB, EFFECTOME, LEGG
- `Knowledge.Intelligence.CounterfactualActions.policy_hides_dynamics` — theorem, proof_draft, MATHLIB, EFFECTOME, LEGG
- `Knowledge.Consciousness.TemporalAccessWindows.Available` — def, definition_or_model, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.TemporalAccessWindows.zero_duration` — theorem, proof_draft, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.TemporalAccessWindows.later_unavailable` — theorem, proof_draft, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.TemporalAccessWindows.duration_monotone` — theorem, proof_draft, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.TemporalAccessWindows.JointAccessTarget` — def, open_proposition, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.TemporalAccessWindows.disjoint_no_joint` — theorem, proof_draft, MATHLIB, GNWT, RPT
- `Knowledge.Consciousness.AccessVersusStorage.Stored` — def, definition_or_model, MATHLIB, GNWT, MEMTRACE
- `Knowledge.Consciousness.AccessVersusStorage.Accessible` — def, definition_or_model, MATHLIB, GNWT, MEMTRACE
- `Knowledge.Consciousness.AccessVersusStorage.accessible_implies_stored` — theorem, proof_draft, MATHLIB, GNWT, MEMTRACE
- `Knowledge.Consciousness.AccessVersusStorage.stored_not_accessible` — theorem, proof_draft, MATHLIB, GNWT, MEMTRACE
- `Knowledge.Consciousness.FeedbackDiscrimination.step` — def, definition_or_model, MATHLIB, RPT, IIT
- `Knowledge.Consciousness.FeedbackDiscrimination.two_step` — theorem, proof_draft, MATHLIB, RPT, IIT
- `Knowledge.Consciousness.FeedbackDiscrimination.broken_loop` — theorem, proof_draft, MATHLIB, RPT, IIT
- `Knowledge.Consciousness.FeedbackDiscrimination.reciprocal_effect` — theorem, proof_draft, MATHLIB, RPT, IIT
- `Knowledge.Consciousness.FeedbackDiscrimination.ConsciousAccessHypothesis` — def, open_proposition, MATHLIB, RPT, IIT
- `Knowledge.Emergence.MeanFieldThreshold.activated` — def, definition_or_model, MATHLIB, AVALANCHES
- `Knowledge.Emergence.MeanFieldThreshold.collective` — def, definition_or_model, MATHLIB, AVALANCHES
- `Knowledge.Emergence.MeanFieldThreshold.two_subthreshold_collective` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.MeanFieldThreshold.one_sufficient` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.MeanFieldThreshold.inhibition_blocks` — theorem, proof_draft, MATHLIB, AVALANCHES
- `Knowledge.Emergence.DistributedParity.parity` — def, definition_or_model, MATHLIB, INFOMORPHIC
- `Knowledge.Emergence.DistributedParity.no_first_decoder` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Emergence.DistributedParity.no_second_decoder` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Emergence.DistributedParity.joint_decoder` — theorem, proof_draft, MATHLIB, INFOMORPHIC
- `Knowledge.Emergence.QuorumRobustness.passes` — def, definition_or_model, MATHLIB, SMALL-WORLD
- `Knowledge.Emergence.QuorumRobustness.survives_loss` — theorem, proof_draft, MATHLIB, SMALL-WORLD
- `Knowledge.Emergence.QuorumRobustness.insufficient_margin` — theorem, proof_draft, MATHLIB, SMALL-WORLD
- `Knowledge.Emergence.QuorumRobustness.minimal_quorum` — theorem, proof_draft, MATHLIB, SMALL-WORLD
- `Knowledge.Emergence.QuorumRobustness.one_failure_breaks_exact` — theorem, proof_draft, MATHLIB, SMALL-WORLD
- `Knowledge.CrossDomain.DistributedReadoutBridge.total_cannot_recover_stimulus` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY, NERVA-FRAME
- `Knowledge.CrossDomain.DistributedReadoutBridge.difference_can_recover` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY, NERVA-FRAME
- `Knowledge.CrossDomain.LatentMemoryCueBridge.silent_observation_insufficient` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, NERVA-DEFERRED
- `Knowledge.CrossDomain.LatentMemoryCueBridge.revealing_cue_sufficient` — theorem, proof_draft, MATHLIB, SYNAPTIC-WM, NERVA-DEFERRED
- `Knowledge.CrossDomain.LatentMemoryCueBridge.NativeCueAccessTarget` — def, open_proposition, MATHLIB, SYNAPTIC-WM, NERVA-DEFERRED
- `Knowledge.CrossDomain.TimingGateBridge.identical_emission_different_gate` — theorem, proof_draft, MATHLIB, OSCILLATIONS, NERVA-CORE
- `Knowledge.CrossDomain.TimingGateBridge.phase_preserving_retiming` — theorem, proof_draft, MATHLIB, OSCILLATIONS, NERVA-CORE
- `Knowledge.CrossDomain.TimingGateBridge.NativeTimingTarget` — def, open_proposition, MATHLIB, OSCILLATIONS, NERVA-CORE
- `Knowledge.CrossDomain.ConsolidationTurnoverBridge.selective` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.CrossDomain.ConsolidationTurnoverBridge.selective_change` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.CrossDomain.ConsolidationTurnoverBridge.equal_sensitivity_preserves` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.CrossDomain.ConsolidationTurnoverBridge.conservation_not_selectivity` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-HORIZON
- `Knowledge.CrossDomain.EligibilityModulationBridge.equal_traces_equal_updates` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.CrossDomain.EligibilityModulationBridge.impossible_selective_modulation` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.CrossDomain.EligibilityModulationBridge.zero_trace_selectivity` — theorem, proof_draft, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.CrossDomain.EligibilityModulationBridge.EndogenousEligibilitySeparationTarget` — def, open_proposition, MATHLIB, ELIGIBILITY, NERVA-COUPLING
- `Knowledge.CrossDomain.CompressionAndLocalLearning.sufficiency_equivalence` — theorem, proof_draft, MATHLIB, BOTTLENECK, NERVA-COUPLING
- `Knowledge.CrossDomain.CompressionAndLocalLearning.joint_local_targets` — theorem, proof_draft, MATHLIB, BOTTLENECK, NERVA-COUPLING
- `Knowledge.CrossDomain.CompressionAndLocalLearning.local_target_blocks_joint` — theorem, proof_draft, MATHLIB, BOTTLENECK, NERVA-COUPLING
- `Knowledge.CrossDomain.MixedInteractionBridge.mixed_is_interaction` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY, INFOMORPHIC
- `Knowledge.CrossDomain.MixedInteractionBridge.nonzero_mixed_not_additive` — theorem, proof_draft, MATHLIB, MIXED-SELECTIVITY, INFOMORPHIC
- `Knowledge.CrossDomain.RobustAssemblyBridge.safeMargin` — def, definition_or_model, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.CrossDomain.RobustAssemblyBridge.safe_native_quorum` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.CrossDomain.RobustAssemblyBridge.exact_gate_fragile` — theorem, proof_draft, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.CrossDomain.RobustAssemblyBridge.AssemblyInterventionTarget` — def, open_proposition, MATHLIB, ENGRAM, NERVA-DEFERRED
- `Knowledge.Counterexamples.HiddenInformationWitnesses.equal_sum_distinct_states` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Counterexamples.HiddenInformationWitnesses.equal_output_different_jacobian_toy` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Counterexamples.HiddenInformationWitnesses.predictive_compression_can_discard` — theorem, proof_draft, MATHLIB, NERVA-FRAME
- `Knowledge.Counterexamples.FunctionalMetricLimits.contrast` — def, definition_or_model, MATHLIB, NERVA-DEFERRED
- `Knowledge.Counterexamples.FunctionalMetricLimits.activity` — def, definition_or_model, MATHLIB, NERVA-DEFERRED
- `Knowledge.Counterexamples.FunctionalMetricLimits.increased_activity_worse_contrast` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.Counterexamples.FunctionalMetricLimits.same_activity_opposite_selectivity` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.Counterexamples.FunctionalMetricLimits.positive_target_not_specific` — theorem, proof_draft, MATHLIB, NERVA-DEFERRED
- `Knowledge.OpenProblems.DistributedCognitionAgenda.RobustDistributedMemoryProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM
- `Knowledge.OpenProblems.DistributedCognitionAgenda.EmergentContextRoutingProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM
- `Knowledge.OpenProblems.DistributedCognitionAgenda.LatentSelectiveRecallProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM
- `Knowledge.OpenProblems.DistributedCognitionAgenda.PlasticTurnoverProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM
- `Knowledge.OpenProblems.DistributedCognitionAgenda.JointLocalPredictiveAccessProblem` — def, open_proposition, MATHLIB, NERVA-FRAME, MIXED-SELECTIVITY, SYNAPTIC-WM

## v0.8 – zusätzliche Module

- [`Knowledge.Foundations.InterventionIdentification`](lean/Knowledge/Foundations/InterventionIdentification.lean) — Identification of a mechanism by a family of intervention observations (MATHLIB, NERVA-FRAME, ANGLUIN)
- [`Knowledge.Foundations.EquivariantReadout`](lean/Knowledge/Foundations/EquivariantReadout.lean) — Equivariance of local dynamics and invariant observations (MATHLIB)
- [`Knowledge.Mathematics.ScalarBifurcation`](lean/Knowledge/Mathematics/ScalarBifurcation.lean) — Cubic normal form, fixed points and local direction of drift (MATHLIB)
- [`Knowledge.Mathematics.LineAttractor`](lean/Knowledge/Mathematics/LineAttractor.lean) — Neutral memory coordinate with transverse relaxation (MATHLIB, LINE-ATTRACTOR)
- [`Knowledge.Mathematics.FiniteFourierToy`](lean/Knowledge/Mathematics/FiniteFourierToy.lean) — Two-bin transform: DC component and alternating component (MATHLIB)
- [`Knowledge.Mathematics.SoftThreshold`](lean/Knowledge/Mathematics/SoftThreshold.lean) — Scalar shrinkage and sparsity-penalized squared loss (MATHLIB, SPARSE-CODING)
- [`Knowledge.Mathematics.UncertaintyIntervals`](lean/Knowledge/Mathematics/UncertaintyIntervals.lean) — Robust prediction using intervals and intersecting constraints (MATHLIB)
- [`Knowledge.Mathematics.FiniteDifferences`](lean/Knowledge/Mathematics/FiniteDifferences.lean) — Discrete derivatives distinguish slopes from offsets and curvature (MATHLIB)
- [`Knowledge.ComputerScience.DistinguishingWords`](lean/Knowledge/ComputerScience/DistinguishingWords.lean) — Finite machine behavioral distinction by input words (MATHLIB, ANGLUIN)
- [`Knowledge.ComputerScience.ResourceTradeoffs`](lean/Knowledge/ComputerScience/ResourceTradeoffs.lean) — Work, latency and resource bounds in a parallel schedule abstraction (MATHLIB)
- [`Knowledge.ComputerScience.MonotoneEventBuffers`](lean/Knowledge/ComputerScience/MonotoneEventBuffers.lean) — Queue accounting with explicit capacity and event loss (MATHLIB)
- [`Knowledge.ArtificialIntelligence.VersionSpace`](lean/Knowledge/ArtificialIntelligence/VersionSpace.lean) — Learning as elimination of inconsistent hypotheses (MATHLIB, ANGLUIN)
- [`Knowledge.ArtificialIntelligence.PredictionResidualCoding`](lean/Knowledge/ArtificialIntelligence/PredictionResidualCoding.lean) — Residual coding with exact prediction-plus-error reconstruction (MATHLIB, PREDINFO)
- [`Knowledge.ArtificialIntelligence.PrototypeSeparation`](lean/Knowledge/ArtificialIntelligence/PrototypeSeparation.lean) — Nearest prototype robustness from metric triangle inequalities (MATHLIB)
- [`Knowledge.ArtificialIntelligence.DiagonalCredit`](lean/Knowledge/ArtificialIntelligence/DiagonalCredit.lean) — Credit assignment through independent and shared scalar losses (MATHLIB, NERVA-COUPLING)
- [`Knowledge.Neurobiology.VoltageGatedPlasticity`](lean/Knowledge/Neurobiology/VoltageGatedPlasticity.lean) — Simplified voltage-dependent potentiation with separate traces (MATHLIB, VOLTAGE-STDP)
- [`Knowledge.Neurobiology.LeakyNeuralIntegrator`](lean/Knowledge/Neurobiology/LeakyNeuralIntegrator.lean) — Accumulating input versus leaking stored state (MATHLIB, LINE-ATTRACTOR)
- [`Knowledge.Neurobiology.SparseReconstruction`](lean/Knowledge/Neurobiology/SparseReconstruction.lean) — Two identical dictionary atoms and nonunique sparse representations (MATHLIB, SPARSE-CODING)
- [`Knowledge.Neurobiology.FeedforwardInhibitoryWindow`](lean/Knowledge/Neurobiology/FeedforwardInhibitoryWindow.lean) — Feedforward excitation followed by delayed inhibition (MATHLIB, INHIBITION)
- [`Knowledge.Neurobiology.RecurrentAmplifier`](lean/Knowledge/Neurobiology/RecurrentAmplifier.lean) — Positive feedback and perturbation amplification in two steps (MATHLIB, LINE-ATTRACTOR)
- [`Knowledge.Neurobiology.CorrelatedRelease`](lean/Knowledge/Neurobiology/CorrelatedRelease.lean) — Pairwise release correlations alter coincidence without altering marginals (MATHLIB)
- [`Knowledge.Neurobiology.PushPullCircuit`](lean/Knowledge/Neurobiology/PushPullCircuit.lean) — Opponent responses with saturation and shared baseline (MATHLIB)
- [`Knowledge.Neurobiology.StructuralEdgeHysteresis`](lean/Knowledge/Neurobiology/StructuralEdgeHysteresis.lean) — Separate formation and removal thresholds for a synapse (MATHLIB, NERVA-DEFERRED)
- [`Knowledge.Neurobiology.CompartmentShunting`](lean/Knowledge/Neurobiology/CompartmentShunting.lean) — Conductance-weighted equilibrium and shunting of small signals (MATHLIB, INHIBITION)
- [`Knowledge.Neurobiology.DelayedEligibilityCredit`](lean/Knowledge/Neurobiology/DelayedEligibilityCredit.lean) — Eligibility decay with a later local modulator (MATHLIB, ELIGIBILITY)
- [`Knowledge.Neurobiology.AdaptiveTransmission`](lean/Knowledge/Neurobiology/AdaptiveTransmission.lean) — Synaptic gain adaptation around a target response (MATHLIB)
- [`Knowledge.Intelligence.ActiveIdentification`](lean/Knowledge/Intelligence/ActiveIdentification.lean) — Information acquisition by choosing a distinguishing probe (MATHLIB, ANGLUIN)
- [`Knowledge.Intelligence.FeasiblePlans`](lean/Knowledge/Intelligence/FeasiblePlans.lean) — Planning under hard resources with prefix-monotone costs (MATHLIB)
- [`Knowledge.Intelligence.ClosedLoopAmbiguity`](lean/Knowledge/Intelligence/ClosedLoopAmbiguity.lean) — Observational aliasing and conflicting required actions (MATHLIB)
- [`Knowledge.Consciousness.ReportChannelCapacity`](lean/Knowledge/Consciousness/ReportChannelCapacity.lean) — Report channel cardinality versus distinguishable internal contents (MATHLIB, GNWT, AI-CONSCIOUSNESS)
- [`Knowledge.Consciousness.InterventionResponseRankToy`](lean/Knowledge/Consciousness/InterventionResponseRankToy.lean) — Two intervention axes and linear dependence of observed effects (MATHLIB, PCI, IIT)
- [`Knowledge.Consciousness.AccessUnderPerturbation`](lean/Knowledge/Consciousness/AccessUnderPerturbation.lean) — Operational access robust to a family of disturbances (MATHLIB, GNWT, PCI)
- [`Knowledge.Emergence.ConservationTransport`](lean/Knowledge/Emergence/ConservationTransport.lean) — Local fluxes and conservation in a three-node closed ring (MATHLIB)
- [`Knowledge.Emergence.PairwiseFrustration`](lean/Knowledge/Emergence/PairwiseFrustration.lean) — Locally satisfiable constraints may be globally incompatible (MATHLIB)
- [`Knowledge.Emergence.CooperativeThresholds`](lean/Knowledge/Emergence/CooperativeThresholds.lean) — Collective activation from individually subthreshold contributions (MATHLIB, NERVA-FRAME)
- [`Knowledge.CrossDomain.VoltageInformationBridge`](lean/Knowledge/CrossDomain/VoltageInformationBridge.lean) — Voltage gate is extra information beyond a presynaptic trace (MATHLIB, VOLTAGE-STDP, NERVA-COUPLING)
- [`Knowledge.CrossDomain.LineMemoryReadout`](lean/Knowledge/CrossDomain/LineMemoryReadout.lean) — Preserved line coordinate is not accessible through transverse readout (MATHLIB, LINE-ATTRACTOR, NERVA-FRAME)
- [`Knowledge.CrossDomain.StructuralMemoryBridge`](lean/Knowledge/CrossDomain/StructuralMemoryBridge.lean) — Edge presence stores history in a hysteretic interval (MATHLIB, NERVA-DEFERRED)
- [`Knowledge.CrossDomain.TemporalSpectrumBridge`](lean/Knowledge/CrossDomain/TemporalSpectrumBridge.lean) — Rate summary loses alternating component of a two-bin signal (MATHLIB, NERVA-FRAME)
- [`Knowledge.CrossDomain.QueryLearningBridge`](lean/Knowledge/CrossDomain/QueryLearningBridge.lean) — Intervention separability implies a probe for competing hypotheses (MATHLIB, ANGLUIN, NERVA-FRAME)
- [`Knowledge.CrossDomain.NativePrototypeMargins`](lean/Knowledge/CrossDomain/NativePrototypeMargins.lean) — An externally defined metric margin can certify a fixed native decision (MATHLIB, NERVA-FRAME)
- [`Knowledge.CrossDomain.TemporalInhibitoryBridge`](lean/Knowledge/CrossDomain/TemporalInhibitoryBridge.lean) — Same excitation can produce different detection depending on inhibition timing (MATHLIB, INHIBITION, NERVA-FRAME)
- [`Knowledge.Counterexamples.PerfectReconstructionLimits`](lean/Knowledge/Counterexamples/PerfectReconstructionLimits.lean) — Perfect reconstruction with context does not imply isolated residual decoding (MATHLIB, PREDINFO)
- [`Knowledge.Counterexamples.ConservationWithoutRecall`](lean/Knowledge/Counterexamples/ConservationWithoutRecall.lean) — Conserved aggregate may lose the original distribution after averaging (MATHLIB)
- [`Knowledge.OpenProblems.IdentificationAndDevelopment`](lean/Knowledge/OpenProblems/IdentificationAndDevelopment.lean) — Open goals for emergent learning, diagnosis and capacity (MATHLIB, NERVA-FRAME, ANGLUIN)

### Neue Deklarationen

| Name | Status | Quellen |
|---|---|---|
| `Knowledge.Foundations.InterventionIdentification.Identifies` | definition_or_model | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.Foundations.InterventionIdentification.Agreement` | definition_or_model | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.Foundations.InterventionIdentification.larger_test_family` | proof_draft | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.Foundations.InterventionIdentification.distinguishable_pair_necessary` | proof_draft | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.Foundations.InterventionIdentification.empty_tests_cannot_identify` | proof_draft | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.Foundations.EquivariantReadout.Equivariant` | definition_or_model | MATHLIB |
| `Knowledge.Foundations.EquivariantReadout.InvariantReadout` | definition_or_model | MATHLIB |
| `Knowledge.Foundations.EquivariantReadout.composition_equivariant` | proof_draft | MATHLIB |
| `Knowledge.Foundations.EquivariantReadout.invariant_after_equivariance` | proof_draft | MATHLIB |
| `Knowledge.Foundations.EquivariantReadout.invariant_readout_loses_orbit` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.drift` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.step` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.odd_drift` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.fixed_iff` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.restoring_drift` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.ScalarBifurcation.positive_branch_growth` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.LineAttractor.step` | definition_or_model | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.run` | definition_or_model | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.run_formula` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.line_fixed` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.fixed_requires_line` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.memory_exact` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.LineAttractor.transverse_bound` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Mathematics.FiniteFourierToy.encode` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.FiniteFourierToy.decode` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.FiniteFourierToy.inverse` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteFourierToy.energy` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteFourierToy.alternating_sign` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteFourierToy.dc_invariant_swap` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.SoftThreshold.loss` | definition_or_model | MATHLIB, SPARSE-CODING |
| `Knowledge.Mathematics.SoftThreshold.shrink` | definition_or_model | MATHLIB, SPARSE-CODING |
| `Knowledge.Mathematics.SoftThreshold.zero_zone` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Mathematics.SoftThreshold.positive_zone` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Mathematics.SoftThreshold.zero_optimal` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Mathematics.UncertaintyIntervals.Consistent` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.UncertaintyIntervals.radius` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.UncertaintyIntervals.center` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.UncertaintyIntervals.interval_radius` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.UncertaintyIntervals.intersection` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.UncertaintyIntervals.incompatible_intervals` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteDifferences.first` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.FiniteDifferences.second` | definition_or_model | MATHLIB |
| `Knowledge.Mathematics.FiniteDifferences.offset_invariant` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteDifferences.linear_second_zero` | proof_draft | MATHLIB |
| `Knowledge.Mathematics.FiniteDifferences.quadratic_curvature` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.DistinguishingWords.run` | definition_or_model | MATHLIB, ANGLUIN |
| `Knowledge.ComputerScience.DistinguishingWords.Equivalent` | definition_or_model | MATHLIB, ANGLUIN |
| `Knowledge.ComputerScience.DistinguishingWords.run_append` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ComputerScience.DistinguishingWords.equivalent_step` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ComputerScience.DistinguishingWords.equivalent_initial_output` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ComputerScience.ResourceTradeoffs.Feasible` | definition_or_model | MATHLIB |
| `Knowledge.ComputerScience.ResourceTradeoffs.one_worker` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.ResourceTradeoffs.zero_workers` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.ResourceTradeoffs.sequential_bottleneck` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.backlog` | definition_or_model | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.kept` | definition_or_model | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.dropped` | definition_or_model | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.conservation` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.bounded` | proof_draft | MATHLIB |
| `Knowledge.ComputerScience.MonotoneEventBuffers.no_drop_iff` | proof_draft | MATHLIB |
| `Knowledge.ArtificialIntelligence.VersionSpace.consistent` | definition_or_model | MATHLIB, ANGLUIN |
| `Knowledge.ArtificialIntelligence.VersionSpace.append_intersection` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ArtificialIntelligence.VersionSpace.extra_data_shrinks` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ArtificialIntelligence.VersionSpace.query_eliminates` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.ArtificialIntelligence.VersionSpace.IdentifiableTarget` | open_proposition | MATHLIB, ANGLUIN |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.residual` | definition_or_model | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.reconstruct` | definition_or_model | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.exact_reconstruction` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.residual_collision` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.shifted_baseline` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PredictionResidualCoding.residual_alone_noninjective` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.ArtificialIntelligence.PrototypeSeparation.Correct` | definition_or_model | MATHLIB |
| `Knowledge.ArtificialIntelligence.PrototypeSeparation.robust_nearest` | proof_draft | MATHLIB |
| `Knowledge.ArtificialIntelligence.PrototypeSeparation.disjoint_balls` | proof_draft | MATHLIB |
| `Knowledge.ArtificialIntelligence.DiagonalCredit.loss` | definition_or_model | MATHLIB, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.DiagonalCredit.effectA` | definition_or_model | MATHLIB, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.DiagonalCredit.update_effect` | proof_draft | MATHLIB, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.DiagonalCredit.cross_coupling` | proof_draft | MATHLIB, NERVA-COUPLING |
| `Knowledge.ArtificialIntelligence.DiagonalCredit.decoupled` | proof_draft | MATHLIB, NERVA-COUPLING |
| `Knowledge.Neurobiology.VoltageGatedPlasticity.positivePart` | definition_or_model | MATHLIB, VOLTAGE-STDP |
| `Knowledge.Neurobiology.VoltageGatedPlasticity.potentiation` | definition_or_model | MATHLIB, VOLTAGE-STDP |
| `Knowledge.Neurobiology.VoltageGatedPlasticity.below_fast_threshold` | proof_draft | MATHLIB, VOLTAGE-STDP |
| `Knowledge.Neurobiology.VoltageGatedPlasticity.below_slow_threshold` | proof_draft | MATHLIB, VOLTAGE-STDP |
| `Knowledge.Neurobiology.VoltageGatedPlasticity.above_both` | proof_draft | MATHLIB, VOLTAGE-STDP |
| `Knowledge.Neurobiology.LeakyNeuralIntegrator.step` | definition_or_model | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.LeakyNeuralIntegrator.run` | definition_or_model | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.LeakyNeuralIntegrator.two_inputs` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.LeakyNeuralIntegrator.order_effect` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.LeakyNeuralIntegrator.perfect_integrator` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.SparseReconstruction.reconstruct` | definition_or_model | MATHLIB, SPARSE-CODING |
| `Knowledge.Neurobiology.SparseReconstruction.penalty` | definition_or_model | MATHLIB, SPARSE-CODING |
| `Knowledge.Neurobiology.SparseReconstruction.coefficient_transfer` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Neurobiology.SparseReconstruction.equal_penalty_nonnegative` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Neurobiology.SparseReconstruction.identical_atoms_ambiguous` | proof_draft | MATHLIB, SPARSE-CODING |
| `Knowledge.Neurobiology.FeedforwardInhibitoryWindow.net` | definition_or_model | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.FeedforwardInhibitoryWindow.before_inhibition` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.FeedforwardInhibitoryWindow.after_inhibition` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.FeedforwardInhibitoryWindow.transient_detection` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.RecurrentAmplifier.step` | definition_or_model | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.RecurrentAmplifier.two_step` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.RecurrentAmplifier.equilibrium` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.RecurrentAmplifier.perturbation_gain` | proof_draft | MATHLIB, LINE-ATTRACTOR |
| `Knowledge.Neurobiology.CorrelatedRelease.JointRelease` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.marginalA` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.marginalB` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.covariance` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.coincidence_upperA` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.coincidence_lower` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.CorrelatedRelease.zero_covariance_iff` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.PushPullCircuit.pos` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.PushPullCircuit.opponent` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.PushPullCircuit.activity` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.PushPullCircuit.signed_recovery` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.PushPullCircuit.unsigned_activity` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.StructuralEdgeHysteresis.update` | definition_or_model | MATHLIB, NERVA-DEFERRED |
| `Knowledge.Neurobiology.StructuralEdgeHysteresis.stable_band` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.Neurobiology.StructuralEdgeHysteresis.pruning` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.Neurobiology.StructuralEdgeHysteresis.formation` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.Neurobiology.StructuralEdgeHysteresis.band_retains_history` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.Neurobiology.CompartmentShunting.equilibrium` | definition_or_model | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.CompartmentShunting.equal_reversal` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.CompartmentShunting.deviation` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.CompartmentShunting.attenuation` | proof_draft | MATHLIB, INHIBITION |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.trace` | definition_or_model | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.update` | definition_or_model | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.next_lag` | proof_draft | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.modulator_zero` | proof_draft | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.opposing_modulator` | proof_draft | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.DelayedEligibilityCredit.decay_credit` | proof_draft | MATHLIB, ELIGIBILITY |
| `Knowledge.Neurobiology.AdaptiveTransmission.gainStep` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.AdaptiveTransmission.error` | definition_or_model | MATHLIB |
| `Knowledge.Neurobiology.AdaptiveTransmission.error_step` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.AdaptiveTransmission.no_stimulus_no_change` | proof_draft | MATHLIB |
| `Knowledge.Neurobiology.AdaptiveTransmission.exact_one_step` | proof_draft | MATHLIB |
| `Knowledge.Intelligence.ActiveIdentification.resolves` | definition_or_model | MATHLIB, ANGLUIN |
| `Knowledge.Intelligence.ActiveIdentification.PassiveAmbiguity` | definition_or_model | MATHLIB, ANGLUIN |
| `Knowledge.Intelligence.ActiveIdentification.passive_probe_not_resolving` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.Intelligence.ActiveIdentification.active_probe_possible` | proof_draft | MATHLIB, ANGLUIN |
| `Knowledge.Intelligence.FeasiblePlans.total` | definition_or_model | MATHLIB |
| `Knowledge.Intelligence.FeasiblePlans.Feasible` | definition_or_model | MATHLIB |
| `Knowledge.Intelligence.FeasiblePlans.append_cost` | proof_draft | MATHLIB |
| `Knowledge.Intelligence.FeasiblePlans.prefix_feasible` | proof_draft | MATHLIB |
| `Knowledge.Intelligence.FeasiblePlans.append_with_budget` | proof_draft | MATHLIB |
| `Knowledge.Intelligence.ClosedLoopAmbiguity.PolicyCorrect` | definition_or_model | MATHLIB |
| `Knowledge.Intelligence.ClosedLoopAmbiguity.conflicting_actions` | proof_draft | MATHLIB |
| `Knowledge.Intelligence.ClosedLoopAmbiguity.HistoryPolicyTarget` | open_proposition | MATHLIB |
| `Knowledge.Consciousness.ReportChannelCapacity.CompleteReport` | definition_or_model | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.ReportChannelCapacity.complete_implies_injective` | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.ReportChannelCapacity.finite_report_bound` | proof_draft | MATHLIB, GNWT, AI-CONSCIOUSNESS |
| `Knowledge.Consciousness.InterventionResponseRankToy.response` | definition_or_model | MATHLIB, PCI, IIT |
| `Knowledge.Consciousness.InterventionResponseRankToy.determinant` | definition_or_model | MATHLIB, PCI, IIT |
| `Knowledge.Consciousness.InterventionResponseRankToy.dependent_response` | proof_draft | MATHLIB, PCI, IIT |
| `Knowledge.Consciousness.InterventionResponseRankToy.invertible_response` | proof_draft | MATHLIB, PCI, IIT |
| `Knowledge.Consciousness.AccessUnderPerturbation.Accessible` | definition_or_model | MATHLIB, GNWT, PCI |
| `Knowledge.Consciousness.AccessUnderPerturbation.RobustAccess` | definition_or_model | MATHLIB, GNWT, PCI |
| `Knowledge.Consciousness.AccessUnderPerturbation.robust_contains_baseline` | proof_draft | MATHLIB, GNWT, PCI |
| `Knowledge.Consciousness.AccessUnderPerturbation.shrink_perturbation_family` | proof_draft | MATHLIB, GNWT, PCI |
| `Knowledge.Consciousness.AccessUnderPerturbation.ExperienceLinkHypothesis` | open_proposition | MATHLIB, GNWT, PCI |
| `Knowledge.Emergence.ConservationTransport.step` | definition_or_model | MATHLIB |
| `Knowledge.Emergence.ConservationTransport.mass` | definition_or_model | MATHLIB |
| `Knowledge.Emergence.ConservationTransport.total_conserved` | proof_draft | MATHLIB |
| `Knowledge.Emergence.ConservationTransport.local_change_nonzero` | proof_draft | MATHLIB |
| `Knowledge.Emergence.ConservationTransport.uniform_flux_stationary` | proof_draft | MATHLIB |
| `Knowledge.Emergence.PairwiseFrustration.opposed` | definition_or_model | MATHLIB |
| `Knowledge.Emergence.PairwiseFrustration.triangle_impossible` | proof_draft | MATHLIB |
| `Knowledge.Emergence.PairwiseFrustration.each_pair_possible` | proof_draft | MATHLIB |
| `Knowledge.Emergence.PairwiseFrustration.GlobalSatisfiable` | definition_or_model | MATHLIB |
| `Knowledge.Emergence.CooperativeThresholds.active` | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.Emergence.CooperativeThresholds.cooperative` | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.Emergence.CooperativeThresholds.inhibition_blocks` | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.VoltageInformationBridge.presynaptic_only_insufficient` | proof_draft | MATHLIB, VOLTAGE-STDP, NERVA-COUPLING |
| `Knowledge.CrossDomain.VoltageInformationBridge.full_pair_sufficient` | proof_draft | MATHLIB, VOLTAGE-STDP, NERVA-COUPLING |
| `Knowledge.CrossDomain.LineMemoryReadout.line_memory_not_transverse` | proof_draft | MATHLIB, LINE-ATTRACTOR, NERVA-FRAME |
| `Knowledge.CrossDomain.LineMemoryReadout.native_line_readout` | proof_draft | MATHLIB, LINE-ATTRACTOR, NERVA-FRAME |
| `Knowledge.CrossDomain.StructuralMemoryBridge.score_only_cannot_recover_edge` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.CrossDomain.StructuralMemoryBridge.repeated_neutral_update` | proof_draft | MATHLIB, NERVA-DEFERRED |
| `Knowledge.CrossDomain.TemporalSpectrumBridge.dc_insufficient_for_full_trace` | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.TemporalSpectrumBridge.full_transform_sufficient` | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.QueryLearningBridge.full_identification_implies_probe` | proof_draft | MATHLIB, ANGLUIN, NERVA-FRAME |
| `Knowledge.CrossDomain.QueryLearningBridge.ambiguity_survives_without_probe` | proof_draft | MATHLIB, ANGLUIN, NERVA-FRAME |
| `Knowledge.CrossDomain.NativePrototypeMargins.NativeConsistent` | definition_or_model | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.NativePrototypeMargins.native_recall_under_noise` | proof_draft | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.NativePrototypeMargins.NativeMarginProblem` | open_proposition | MATHLIB, NERVA-FRAME |
| `Knowledge.CrossDomain.TemporalInhibitoryBridge.excitation_only_insufficient` | proof_draft | MATHLIB, INHIBITION, NERVA-FRAME |
| `Knowledge.Counterexamples.PerfectReconstructionLimits.residual_cannot_recover_observation` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.Counterexamples.PerfectReconstructionLimits.context_and_residual_suffice` | proof_draft | MATHLIB, PREDINFO |
| `Knowledge.Counterexamples.ConservationWithoutRecall.average` | definition_or_model | MATHLIB |
| `Knowledge.Counterexamples.ConservationWithoutRecall.sum_conserved` | proof_draft | MATHLIB |
| `Knowledge.Counterexamples.ConservationWithoutRecall.original_not_recoverable` | proof_draft | MATHLIB |
| `Knowledge.OpenProblems.IdentificationAndDevelopment.JointNativeRecallTarget` | open_proposition | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.OpenProblems.IdentificationAndDevelopment.RobustRetentionTarget` | open_proposition | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.OpenProblems.IdentificationAndDevelopment.EmergentAssignmentTarget` | open_proposition | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.OpenProblems.IdentificationAndDevelopment.NoninterferenceTarget` | open_proposition | MATHLIB, NERVA-FRAME, ANGLUIN |
| `Knowledge.OpenProblems.IdentificationAndDevelopment.DiagnosticSeparabilityTarget` | open_proposition | MATHLIB, NERVA-FRAME, ANGLUIN |

## Neue Module v0.9

### [Knowledge.Foundations.InterventionCommutation](lean/Knowledge/Foundations/InterventionCommutation.lean)

Order sensitivity of causal interventions (MATHLIB).

- `Knowledge.Foundations.InterventionCommutation.Commute` — definition_or_model
- `Knowledge.Foundations.InterventionCommutation.ObservableCommute` — definition_or_model
- `Knowledge.Foundations.InterventionCommutation.commute_observable` — proof_draft
- `Knowledge.Foundations.InterventionCommutation.injective_observation_reflects` — proof_draft
- `Knowledge.Foundations.InterventionCommutation.commute_symmetric` — proof_draft
- `Knowledge.Foundations.InterventionCommutation.commuting_composition` — proof_draft

### [Knowledge.Foundations.ObservationProducts](lean/Knowledge/Foundations/ObservationProducts.lean)

Joint observation and strict information refinement (MATHLIB, NERVA-COUPLING).

- `Knowledge.Foundations.ObservationProducts.Joint` — definition_or_model
- `Knowledge.Foundations.ObservationProducts.joint_preserves_left` — proof_draft
- `Knowledge.Foundations.ObservationProducts.joint_preserves_right` — proof_draft
- `Knowledge.Foundations.ObservationProducts.joint_factor_pair` — proof_draft
- `Knowledge.Foundations.ObservationProducts.joint_collision` — proof_draft

### [Knowledge.Mathematics.ContractionWithInputs](lean/Knowledge/Mathematics/ContractionWithInputs.lean)

Input-to-state incremental stability in a metric space (MATHLIB, FADING).

- `Knowledge.Mathematics.ContractionWithInputs.trajectory` — definition_or_model
- `Knowledge.Mathematics.ContractionWithInputs.one_step_bound` — proof_draft
- `Knowledge.Mathematics.ContractionWithInputs.invariant_error_tube` — proof_draft

### [Knowledge.Mathematics.FiniteEnergyBudget](lean/Knowledge/Mathematics/FiniteEnergyBudget.lean)

Finite dissipation and cumulative expenditure (MATHLIB).

- `Knowledge.Mathematics.FiniteEnergyBudget.Dissipative` — definition_or_model
- `Knowledge.Mathematics.FiniteEnergyBudget.cumulative_cost` — proof_draft
- `Knowledge.Mathematics.FiniteEnergyBudget.finite_budget` — proof_draft
- `Knowledge.Mathematics.FiniteEnergyBudget.constant_cost_limit` — proof_draft

### [Knowledge.Mathematics.QuadraticFormLearning](lean/Knowledge/Mathematics/QuadraticFormLearning.lean)

Directional learning interference and positive semidefinite two-feature geometry (MATHLIB).

- `Knowledge.Mathematics.QuadraticFormLearning.quad` — definition_or_model
- `Knowledge.Mathematics.QuadraticFormLearning.complete_square` — proof_draft
- `Knowledge.Mathematics.QuadraticFormLearning.nonnegative_quadratic` — proof_draft
- `Knowledge.Mathematics.QuadraticFormLearning.negative_direction` — proof_draft

### [Knowledge.Mathematics.LogOddsEvidence](lean/Knowledge/Mathematics/LogOddsEvidence.lean)

Additive evidence in odds coordinates (MATHLIB).

- `Knowledge.Mathematics.LogOddsEvidence.oddsUpdate` — definition_or_model
- `Knowledge.Mathematics.LogOddsEvidence.oddsToProbability` — definition_or_model
- `Knowledge.Mathematics.LogOddsEvidence.independent_evidence_order` — proof_draft
- `Knowledge.Mathematics.LogOddsEvidence.inverse_evidence` — proof_draft
- `Knowledge.Mathematics.LogOddsEvidence.log_evidence` — proof_draft
- `Knowledge.Mathematics.LogOddsEvidence.probability_bounded` — proof_draft

### [Knowledge.Mathematics.FiniteSampleIdentities](lean/Knowledge/Mathematics/FiniteSampleIdentities.lean)

Empirical mean merging and variance decomposition (MATHLIB).

- `Knowledge.Mathematics.FiniteSampleIdentities.mergeMean` — definition_or_model
- `Knowledge.Mathematics.FiniteSampleIdentities.pairVariance` — definition_or_model
- `Knowledge.Mathematics.FiniteSampleIdentities.pair_variance_gap` — proof_draft
- `Knowledge.Mathematics.FiniteSampleIdentities.merge_mean_shift` — proof_draft
- `Knowledge.Mathematics.FiniteSampleIdentities.merge_symmetric` — proof_draft
- `Knowledge.Mathematics.FiniteSampleIdentities.merged_mean_between` — proof_draft

### [Knowledge.Mathematics.AdaptiveFilterSensitivity](lean/Knowledge/Mathematics/AdaptiveFilterSensitivity.lean)

Impulse responses and filter perturbations (MATHLIB).

- `Knowledge.Mathematics.AdaptiveFilterSensitivity.filterStep` — definition_or_model
- `Knowledge.Mathematics.AdaptiveFilterSensitivity.impulseResponse` — definition_or_model
- `Knowledge.Mathematics.AdaptiveFilterSensitivity.impulse_recurrence` — proof_draft
- `Knowledge.Mathematics.AdaptiveFilterSensitivity.superposition_step` — proof_draft
- `Knowledge.Mathematics.AdaptiveFilterSensitivity.perturbation_exact` — proof_draft
- `Knowledge.Mathematics.AdaptiveFilterSensitivity.impulse_abs_bound` — proof_draft

### [Knowledge.ComputerScience.CommutativeEventUpdates](lean/Knowledge/ComputerScience/CommutativeEventUpdates.lean)

Reordering independent event handlers (MATHLIB).

- `Knowledge.ComputerScience.CommutativeEventUpdates.run` — definition_or_model
- `Knowledge.ComputerScience.CommutativeEventUpdates.Independent` — definition_or_model
- `Knowledge.ComputerScience.CommutativeEventUpdates.swap_prefix` — proof_draft
- `Knowledge.ComputerScience.CommutativeEventUpdates.swap_middle` — proof_draft

### [Knowledge.ComputerScience.ReadWriteFootprints](lean/Knowledge/ComputerScience/ReadWriteFootprints.lean)

Functional state updates with disjoint write regions (MATHLIB).

- `Knowledge.ComputerScience.ReadWriteFootprints.writeAt` — definition_or_model
- `Knowledge.ComputerScience.ReadWriteFootprints.read_written` — proof_draft
- `Knowledge.ComputerScience.ReadWriteFootprints.read_other` — proof_draft
- `Knowledge.ComputerScience.ReadWriteFootprints.disjoint_writes_commute` — proof_draft
- `Knowledge.ComputerScience.ReadWriteFootprints.last_write_wins` — proof_draft

### [Knowledge.ComputerScience.PrefixCodeBudget](lean/Knowledge/ComputerScience/PrefixCodeBudget.lean)

Distinct encoded histories and bounded binary code spaces (MATHLIB).

- `Knowledge.ComputerScience.PrefixCodeBudget.ExactDecode` — definition_or_model
- `Knowledge.ComputerScience.PrefixCodeBudget.exact_implies_injective` — proof_draft
- `Knowledge.ComputerScience.PrefixCodeBudget.finite_encoding_bound` — proof_draft
- `Knowledge.ComputerScience.PrefixCodeBudget.binary_budget` — proof_draft

### [Knowledge.ArtificialIntelligence.UnsupervisedPermutation](lean/Knowledge/ArtificialIntelligence/UnsupervisedPermutation.lean)

Latent-label permutation ambiguity and prediction invariance (MATHLIB, NERVA-FRAME).

- `Knowledge.ArtificialIntelligence.UnsupervisedPermutation.ObservableModel` — definition_or_model
- `Knowledge.ArtificialIntelligence.UnsupervisedPermutation.relabelEncoder` — definition_or_model
- `Knowledge.ArtificialIntelligence.UnsupervisedPermutation.relabelDecoder` — definition_or_model
- `Knowledge.ArtificialIntelligence.UnsupervisedPermutation.relabel_invisible` — proof_draft
- `Knowledge.ArtificialIntelligence.UnsupervisedPermutation.label_identity_not_necessary` — proof_draft

### [Knowledge.ArtificialIntelligence.ReplayImportance](lean/Knowledge/ArtificialIntelligence/ReplayImportance.lean)

Replay sampling bias in a two-context population (MATHLIB, CLS).

- `Knowledge.ArtificialIntelligence.ReplayImportance.mix` — definition_or_model
- `Knowledge.ArtificialIntelligence.ReplayImportance.sampling_bias` — proof_draft
- `Knowledge.ArtificialIntelligence.ReplayImportance.bias_vanishes_equal_effect` — proof_draft
- `Knowledge.ArtificialIntelligence.ReplayImportance.importance_correction` — proof_draft
- `Knowledge.ArtificialIntelligence.ReplayImportance.sampling_bias_bound` — proof_draft

### [Knowledge.ArtificialIntelligence.PredictionSufficiency](lean/Knowledge/ArtificialIntelligence/PredictionSufficiency.lean)

Future-relevant compression as conditional factorization (MATHLIB, BOTTLENECK-ORIGINAL).

- `Knowledge.ArtificialIntelligence.PredictionSufficiency.PredictivelySufficient` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictionSufficiency.downstream_prediction` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictionSufficiency.insufficient_collision` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictionSufficiency.deterministic_refinement` — proof_draft

### [Knowledge.ArtificialIntelligence.ImplicitObjective](lean/Knowledge/ArtificialIntelligence/ImplicitObjective.lean)

Local rule versus externally prescribed update (MATHLIB, NERVA-COUPLING).

- `Knowledge.ArtificialIntelligence.ImplicitObjective.mismatch` — definition_or_model
- `Knowledge.ArtificialIntelligence.ImplicitObjective.equal_target_zero` — proof_draft
- `Knowledge.ArtificialIntelligence.ImplicitObjective.opposite_targets_total_error` — proof_draft
- `Knowledge.ArtificialIntelligence.ImplicitObjective.opposite_targets_lower_bound` — proof_draft
- `Knowledge.ArtificialIntelligence.ImplicitObjective.midpoint_optimal` — proof_draft

### [Knowledge.Neurobiology.ReleaseRecoveryIdentifiability](lean/Knowledge/Neurobiology/ReleaseRecoveryIdentifiability.lean)

Distinguishing release and recovery in paired-pulse experiments (MATHLIB, RELEASE-CODE, SHORTTERM).

- `Knowledge.Neurobiology.ReleaseRecoveryIdentifiability.secondResponse` — definition_or_model
- `Knowledge.Neurobiology.ReleaseRecoveryIdentifiability.paired_pulse_formula` — proof_draft
- `Knowledge.Neurobiology.ReleaseRecoveryIdentifiability.paired_pulse_deficit` — proof_draft
- `Knowledge.Neurobiology.ReleaseRecoveryIdentifiability.paired_pulse_identifies_recovery` — proof_draft

### [Knowledge.Neurobiology.ThreeFactorEligibility](lean/Knowledge/Neurobiology/ThreeFactorEligibility.lean)

Three-factor update under delayed modulation (not a NERVA reward design) (MATHLIB, DISTAL-MODULATION, ELIGIBILITY).

- `Knowledge.Neurobiology.ThreeFactorEligibility.taggedUpdate` — definition_or_model
- `Knowledge.Neurobiology.ThreeFactorEligibility.retainedTag` — definition_or_model
- `Knowledge.Neurobiology.ThreeFactorEligibility.tag_delay_scaling` — proof_draft
- `Knowledge.Neurobiology.ThreeFactorEligibility.no_tag_no_update` — proof_draft
- `Knowledge.Neurobiology.ThreeFactorEligibility.update_difference` — proof_draft
- `Knowledge.Neurobiology.ThreeFactorEligibility.EndogenousModulatorTarget` — open_proposition

### [Knowledge.Neurobiology.IntrinsicCodingGain](lean/Knowledge/Neurobiology/IntrinsicCodingGain.lean)

Scalar intrinsic excitability adaptation and moment mismatch (MATHLIB, SPIKING-ICA).

- `Knowledge.Neurobiology.IntrinsicCodingGain.output` — definition_or_model
- `Knowledge.Neurobiology.IntrinsicCodingGain.biasStep` — definition_or_model
- `Knowledge.Neurobiology.IntrinsicCodingGain.bias_response_error` — proof_draft
- `Knowledge.Neurobiology.IntrinsicCodingGain.same_bias_difference` — proof_draft
- `Knowledge.Neurobiology.IntrinsicCodingGain.zero_gain_collision` — proof_draft

### [Knowledge.Neurobiology.ConductanceEquilibrium](lean/Knowledge/Neurobiology/ConductanceEquilibrium.lean)

Weighted equilibrium potential of two passive conductances (MATHLIB, NERVA-CORE).

- `Knowledge.Neurobiology.ConductanceEquilibrium.current` — definition_or_model
- `Knowledge.Neurobiology.ConductanceEquilibrium.equilibrium` — definition_or_model
- `Knowledge.Neurobiology.ConductanceEquilibrium.current_at_equilibrium` — proof_draft
- `Knowledge.Neurobiology.ConductanceEquilibrium.voltage_difference_current` — proof_draft
- `Knowledge.Neurobiology.ConductanceEquilibrium.unique_equilibrium` — proof_draft

### [Knowledge.Neurobiology.TwoCompartmentExchange](lean/Knowledge/Neurobiology/TwoCompartmentExchange.lean)

Passive intercompartment exchange with distinct leak and coupling modes (MATHLIB, DENDRITES).

- `Knowledge.Neurobiology.TwoCompartmentExchange.firstStep` — definition_or_model
- `Knowledge.Neurobiology.TwoCompartmentExchange.secondStep` — definition_or_model
- `Knowledge.Neurobiology.TwoCompartmentExchange.common_mode` — proof_draft
- `Knowledge.Neurobiology.TwoCompartmentExchange.differential_mode` — proof_draft
- `Knowledge.Neurobiology.TwoCompartmentExchange.symmetric_input_stays_symmetric` — proof_draft
- `Knowledge.Neurobiology.TwoCompartmentExchange.differential_erasure` — proof_draft

### [Knowledge.Neurobiology.FacilitationDepressionTradeoff](lean/Knowledge/Neurobiology/FacilitationDepressionTradeoff.lean)

Two-pulse facilitation competing with resource depletion (MATHLIB, RELEASE-CODE, SHORTTERM).

- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.response1` — definition_or_model
- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.response2` — definition_or_model
- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.paired_difference` — proof_draft
- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.facilitation_dominates` — proof_draft
- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.depression_dominates` — proof_draft
- `Knowledge.Neurobiology.FacilitationDepressionTradeoff.no_facilitation` — proof_draft

### [Knowledge.Neurobiology.LocalCalciumIntegration](lean/Knowledge/Neurobiology/LocalCalciumIntegration.lean)

Calcium accumulation under repeated impulses and threshold saturation (MATHLIB, VOLTAGE-STDP).

- `Knowledge.Neurobiology.LocalCalciumIntegration.calciumStep` — definition_or_model
- `Knowledge.Neurobiology.LocalCalciumIntegration.twoPulses` — definition_or_model
- `Knowledge.Neurobiology.LocalCalciumIntegration.two_pulse_formula` — proof_draft
- `Knowledge.Neurobiology.LocalCalciumIntegration.pulse_order_difference` — proof_draft
- `Knowledge.Neurobiology.LocalCalciumIntegration.bounded_calcium` — proof_draft
- `Knowledge.Neurobiology.LocalCalciumIntegration.CalciumOrderHypothesis` — open_proposition

### [Knowledge.Neurobiology.AdaptiveInhibitionFeedback](lean/Knowledge/Neurobiology/AdaptiveInhibitionFeedback.lean)

Closed-loop activity correction using a plastic inhibitory controller (MATHLIB, INHIBITION, ZENKE).

- `Knowledge.Neurobiology.AdaptiveInhibitionFeedback.activity` — definition_or_model
- `Knowledge.Neurobiology.AdaptiveInhibitionFeedback.inhibitStep` — definition_or_model
- `Knowledge.Neurobiology.AdaptiveInhibitionFeedback.closed_loop_error` — proof_draft
- `Knowledge.Neurobiology.AdaptiveInhibitionFeedback.exact_correction` — proof_draft
- `Knowledge.Neurobiology.AdaptiveInhibitionFeedback.fixed_point` — proof_draft

### [Knowledge.Neurobiology.DevelopmentalGrowthBudget](lean/Knowledge/Neurobiology/DevelopmentalGrowthBudget.lean)

Resource-constrained formation versus maintenance of connections (MATHLIB, NERVA-DEFERRED).

- `Knowledge.Neurobiology.DevelopmentalGrowthBudget.resourceAfter` — definition_or_model
- `Knowledge.Neurobiology.DevelopmentalGrowthBudget.affordable_formation` — proof_draft
- `Knowledge.Neurobiology.DevelopmentalGrowthBudget.tradeoff` — proof_draft
- `Knowledge.Neurobiology.DevelopmentalGrowthBudget.formation_cost_monotone` — proof_draft
- `Knowledge.Neurobiology.DevelopmentalGrowthBudget.AdaptiveAllocationTarget` — open_proposition

### [Knowledge.Neurobiology.EngramCompetitionMargins](lean/Knowledge/Neurobiology/EngramCompetitionMargins.lean)

Allocation robustness under bounded changes of excitability and drive (MATHLIB, ENGRAM).

- `Knowledge.Neurobiology.EngramCompetitionMargins.recruitScore` — definition_or_model
- `Knowledge.Neurobiology.EngramCompetitionMargins.score_difference` — proof_draft
- `Knowledge.Neurobiology.EngramCompetitionMargins.robust_winner` — proof_draft
- `Knowledge.Neurobiology.EngramCompetitionMargins.equal_excitation_competition` — proof_draft

### [Knowledge.Neurobiology.SynapticNoiseMoments](lean/Knowledge/Neurobiology/SynapticNoiseMoments.lean)

Bernoulli synaptic transmission moments for a single weighted event (MATHLIB, RELEASE-CODE).

- `Knowledge.Neurobiology.SynapticNoiseMoments.expectedRelease` — definition_or_model
- `Knowledge.Neurobiology.SynapticNoiseMoments.secondMoment` — definition_or_model
- `Knowledge.Neurobiology.SynapticNoiseMoments.variance` — definition_or_model
- `Knowledge.Neurobiology.SynapticNoiseMoments.variance_formula` — proof_draft
- `Knowledge.Neurobiology.SynapticNoiseMoments.variance_nonnegative` — proof_draft
- `Knowledge.Neurobiology.SynapticNoiseMoments.variance_maximum` — proof_draft
- `Knowledge.Neurobiology.SynapticNoiseMoments.deterministic_release_zero_variance` — proof_draft

### [Knowledge.Neurobiology.PresynapticGainIdentifiability](lean/Knowledge/Neurobiology/PresynapticGainIdentifiability.lean)

Ambiguous release and postsynaptic gain under a fixed mean response (MATHLIB, RELEASE-CODE).

- `Knowledge.Neurobiology.PresynapticGainIdentifiability.meanResponse` — definition_or_model
- `Knowledge.Neurobiology.PresynapticGainIdentifiability.scale_equivalence` — proof_draft
- `Knowledge.Neurobiology.PresynapticGainIdentifiability.response_collision` — proof_draft
- `Knowledge.Neurobiology.PresynapticGainIdentifiability.known_nonzero_probability_identifies_weight` — proof_draft

### [Knowledge.Intelligence.PolicyEquivalence](lean/Knowledge/Intelligence/PolicyEquivalence.lean)

Action-equivalent observations and information requirements for decisions (MATHLIB, LEGG).

- `Knowledge.Intelligence.PolicyEquivalence.CanImplement` — definition_or_model
- `Knowledge.Intelligence.PolicyEquivalence.policy_information_limit` — proof_draft
- `Knowledge.Intelligence.PolicyEquivalence.injective_observation_sufficient` — proof_draft

### [Knowledge.Intelligence.ModelPredictiveSafety](lean/Knowledge/Intelligence/ModelPredictiveSafety.lean)

Finite-horizon error accumulation for open-loop forecasts (MATHLIB).

- `Knowledge.Intelligence.ModelPredictiveSafety.errorBudget` — definition_or_model
- `Knowledge.Intelligence.ModelPredictiveSafety.horizon_error` — proof_draft
- `Knowledge.Intelligence.ModelPredictiveSafety.robust_horizon_margin` — proof_draft

### [Knowledge.Intelligence.HierarchicalOptionSemantics](lean/Knowledge/Intelligence/HierarchicalOptionSemantics.lean)

Composition of verified subgoal transitions (MATHLIB, LEGG).

- `Knowledge.Intelligence.HierarchicalOptionSemantics.Reaches` — definition_or_model
- `Knowledge.Intelligence.HierarchicalOptionSemantics.compose_subgoals` — proof_draft
- `Knowledge.Intelligence.HierarchicalOptionSemantics.strengthen_precondition` — proof_draft
- `Knowledge.Intelligence.HierarchicalOptionSemantics.weaken_postcondition` — proof_draft

### [Knowledge.Consciousness.AccessComposition](lean/Knowledge/Consciousness/AccessComposition.lean)

Operational information access under composed reporting channels (MATHLIB, GNWT, AI-CONSCIOUSNESS).

- `Knowledge.Consciousness.AccessComposition.Accessible` — definition_or_model
- `Knowledge.Consciousness.AccessComposition.channel_compression_cannot_add_access` — proof_draft
- `Knowledge.Consciousness.AccessComposition.access_closed_under_content_transform` — proof_draft
- `Knowledge.Consciousness.AccessComposition.ExperienceFromAccessHypothesis` — open_proposition

### [Knowledge.Consciousness.DirectedResponseAsymmetry](lean/Knowledge/Consciousness/DirectedResponseAsymmetry.lean)

Different directed intervention effects in a two-component linear system (MATHLIB, IIT, PCI).

- `Knowledge.Consciousness.DirectedResponseAsymmetry.step` — definition_or_model
- `Knowledge.Consciousness.DirectedResponseAsymmetry.influenceXY` — definition_or_model
- `Knowledge.Consciousness.DirectedResponseAsymmetry.influenceYX` — definition_or_model
- `Knowledge.Consciousness.DirectedResponseAsymmetry.xy_effect` — proof_draft
- `Knowledge.Consciousness.DirectedResponseAsymmetry.yx_effect` — proof_draft
- `Knowledge.Consciousness.DirectedResponseAsymmetry.one_way_effect` — proof_draft

### [Knowledge.Consciousness.IndicatorUnderdetermination](lean/Knowledge/Consciousness/IndicatorUnderdetermination.lean)

Non-identification of latent properties by observational indicators (MATHLIB, AI-CONSCIOUSNESS).

- `Knowledge.Consciousness.IndicatorUnderdetermination.Identifies` — definition_or_model
- `Knowledge.Consciousness.IndicatorUnderdetermination.collision_refutes_identification` — proof_draft
- `Knowledge.Consciousness.IndicatorUnderdetermination.constant_indicator_limitation` — proof_draft
- `Knowledge.Consciousness.IndicatorUnderdetermination.PhenomenalIndicatorHypothesis` — open_proposition

### [Knowledge.Emergence.MeanFieldFixedPoints](lean/Knowledge/Emergence/MeanFieldFixedPoints.lean)

Self-consistent mean-field activity with threshold feedback (MATHLIB, HOPFIELD).

- `Knowledge.Emergence.MeanFieldFixedPoints.activation` — definition_or_model
- `Knowledge.Emergence.MeanFieldFixedPoints.step` — definition_or_model
- `Knowledge.Emergence.MeanFieldFixedPoints.zero_fixed` — proof_draft
- `Knowledge.Emergence.MeanFieldFixedPoints.one_fixed` — proof_draft
- `Knowledge.Emergence.MeanFieldFixedPoints.coexistence` — proof_draft
- `Knowledge.Emergence.MeanFieldFixedPoints.feedback_necessary_for_coexistence` — proof_draft

### [Knowledge.Emergence.RedundantThresholdRoutes](lean/Knowledge/Emergence/RedundantThresholdRoutes.lean)

Fault tolerance of parallel activation routes under bounded loss (MATHLIB, NERVA-DEFERRED).

- `Knowledge.Emergence.RedundantThresholdRoutes.Active` — definition_or_model
- `Knowledge.Emergence.RedundantThresholdRoutes.survive_first_loss` — proof_draft
- `Knowledge.Emergence.RedundantThresholdRoutes.survive_any_one_loss` — proof_draft
- `Knowledge.Emergence.RedundantThresholdRoutes.aggregate_not_single_route` — proof_draft

### [Knowledge.Emergence.AsymmetricCouplingModes](lean/Knowledge/Emergence/AsymmetricCouplingModes.lean)

Population mean/difference coupling and collective amplification (MATHLIB, EDGE-CIRCUITS).

- `Knowledge.Emergence.AsymmetricCouplingModes.meanStep` — definition_or_model
- `Knowledge.Emergence.AsymmetricCouplingModes.diffStep` — definition_or_model
- `Knowledge.Emergence.AsymmetricCouplingModes.mean_mode` — proof_draft
- `Knowledge.Emergence.AsymmetricCouplingModes.difference_mode` — proof_draft
- `Knowledge.Emergence.AsymmetricCouplingModes.mean_silent_difference_retained` — proof_draft

### [Knowledge.CrossDomain.TemporalCalciumLocality](lean/Knowledge/CrossDomain/TemporalCalciumLocality.lean)

Pulse count loses calcium-dependent learning information (MATHLIB, NERVA-COUPLING, VOLTAGE-STDP).

- `Knowledge.CrossDomain.TemporalCalciumLocality.summed_pulses_insufficient` — proof_draft
- `Knowledge.CrossDomain.TemporalCalciumLocality.ordered_pair_sufficient` — proof_draft

### [Knowledge.CrossDomain.PairedPulseObservationBridge](lean/Knowledge/CrossDomain/PairedPulseObservationBridge.lean)

A second response resolves one ambiguity in synaptic release (MATHLIB, RELEASE-CODE, NERVA-COUPLING).

- `Knowledge.CrossDomain.PairedPulseObservationBridge.first_pulse_not_enough` — proof_draft
- `Knowledge.CrossDomain.PairedPulseObservationBridge.two_measurements_identify` — proof_draft

### [Knowledge.CrossDomain.FeedbackMemoryConflict](lean/Knowledge/CrossDomain/FeedbackMemoryConflict.lean)

Homeostatic correction can erase a scalar memory readout (MATHLIB, INHIBITION, NERVA-HORIZON).

- `Knowledge.CrossDomain.FeedbackMemoryConflict.exact_homeostasis_erases_drive_difference` — proof_draft
- `Knowledge.CrossDomain.FeedbackMemoryConflict.corrected_activity_not_sufficient_for_drive` — proof_draft

### [Knowledge.CrossDomain.MeanFieldRecallBridge](lean/Knowledge/CrossDomain/MeanFieldRecallBridge.lean)

Shared input can admit two internally distinct fixed responses (MATHLIB, HOPFIELD, NERVA-FRAME).

- `Knowledge.CrossDomain.MeanFieldRecallBridge.input_only_cannot_decode_bistable_state` — proof_draft
- `Knowledge.CrossDomain.MeanFieldRecallBridge.fixed_states_are_separated` — proof_draft

### [Knowledge.CrossDomain.EncodingActionCapacity](lean/Knowledge/CrossDomain/EncodingActionCapacity.lean)

Capacity limits of exact action selection under finite observations (MATHLIB, SHANNON, NERVA-COUPLING).

- `Knowledge.CrossDomain.EncodingActionCapacity.exact_identity_requires_capacity` — proof_draft
- `Knowledge.CrossDomain.EncodingActionCapacity.exact_identity_impossible_small_code` — proof_draft

### [Knowledge.CrossDomain.CompartmentSignalBridge](lean/Knowledge/CrossDomain/CompartmentSignalBridge.lean)

A passive coupling coefficient can destroy differential representations (MATHLIB, DENDRITES, NERVA-COUPLING).

- `Knowledge.CrossDomain.CompartmentSignalBridge.output` — definition_or_model
- `Knowledge.CrossDomain.CompartmentSignalBridge.equalized_compartments_collide` — proof_draft
- `Knowledge.CrossDomain.CompartmentSignalBridge.erased_difference_cannot_be_read` — proof_draft

### [Knowledge.CrossDomain.ReleaseVarianceBridge](lean/Knowledge/CrossDomain/ReleaseVarianceBridge.lean)

Mean-response collisions distinguishable by trial variability (MATHLIB, RELEASE-CODE).

- `Knowledge.CrossDomain.ReleaseVarianceBridge.same_mean_different_variance` — proof_draft
- `Knowledge.CrossDomain.ReleaseVarianceBridge.mean_only_insufficient_for_variance` — proof_draft

### [Knowledge.CrossDomain.TagSelectivityBridge](lean/Knowledge/CrossDomain/TagSelectivityBridge.lean)

A shared modulator cannot distinguish equal local eligibility states (MATHLIB, DISTAL-MODULATION, NERVA-COUPLING).

- `Knowledge.CrossDomain.TagSelectivityBridge.tag_only_cannot_select_opposite_targets` — proof_draft

### [Knowledge.CrossDomain.ObservationOrderBridge](lean/Knowledge/CrossDomain/ObservationOrderBridge.lean)

Observable effects of event order in a calcium integrator (MATHLIB, VOLTAGE-STDP).

- `Knowledge.CrossDomain.ObservationOrderBridge.distinct_pulses_not_independent` — proof_draft

### [Knowledge.Counterexamples.InformationAndInterventionOrder](lean/Knowledge/Counterexamples/InformationAndInterventionOrder.lean)

Observational commutation does not imply actual commutation (MATHLIB).

- `Knowledge.Counterexamples.InformationAndInterventionOrder.setZero` — definition_or_model
- `Knowledge.Counterexamples.InformationAndInterventionOrder.setOne` — definition_or_model
- `Knowledge.Counterexamples.InformationAndInterventionOrder.constant_observation_commutes` — proof_draft
- `Knowledge.Counterexamples.InformationAndInterventionOrder.actual_interventions_do_not_commute` — proof_draft

### [Knowledge.Counterexamples.CalibrationAndInformation](lean/Knowledge/Counterexamples/CalibrationAndInformation.lean)

Perfect average prediction need not distinguish individual inputs (MATHLIB).

- `Knowledge.Counterexamples.CalibrationAndInformation.target` — definition_or_model
- `Knowledge.Counterexamples.CalibrationAndInformation.predictor` — definition_or_model
- `Knowledge.Counterexamples.CalibrationAndInformation.mean_correct` — proof_draft
- `Knowledge.Counterexamples.CalibrationAndInformation.per_input_wrong` — proof_draft

### [Knowledge.Counterexamples.LocalUpdateOrder](lean/Knowledge/Counterexamples/LocalUpdateOrder.lean)

Shared-state reads can invalidate parallel updates despite different write coordinates (MATHLIB).

- `Knowledge.Counterexamples.LocalUpdateOrder.copyRight` — definition_or_model
- `Knowledge.Counterexamples.LocalUpdateOrder.copyLeft` — definition_or_model
- `Knowledge.Counterexamples.LocalUpdateOrder.order_matters` — proof_draft

### [Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda](lean/Knowledge/OpenProblems/IntegratedAdaptiveCausalAgenda.lean)

Open targets: memory, local plasticity, causal access and resources (MATHLIB, NERVA-FRAME, NERVA-COUPLING).

- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.RobustLocalUpdateTarget` — open_proposition
- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.ContinualResourceTarget` — open_proposition
- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.NativeMemoryAfterInterventionTarget` — open_proposition
- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.EndogenousSelectiveModulationTarget` — open_proposition
- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.MechanismIdentificationTarget` — open_proposition
- `Knowledge.OpenProblems.IntegratedAdaptiveCausalAgenda.CrossTimescaleIndependenceHypothesis` — open_proposition


## Neue Module v0.10

- [`Knowledge.Foundations.ObservationLattice`](lean/Knowledge/Foundations/ObservationLattice.lean) — Ordering observations by information refinement (MATHLIB, NERVA-COUPLING)
- [`Knowledge.Foundations.IteratedInterventions`](lean/Knowledge/Foundations/IteratedInterventions.lean) — Repeated intervention and observational invariants (MATHLIB, NERVA-FRAME)
- [`Knowledge.Mathematics.AbsorbingChains`](lean/Knowledge/Mathematics/AbsorbingChains.lean) — Two-state absorbing chain, survival and cumulative hazard (MATHLIB, SHANNON)
- [`Knowledge.Mathematics.CoupledRandomWalk`](lean/Knowledge/Mathematics/CoupledRandomWalk.lean) — Biased random-walk single-step moments (MATHLIB, SHANNON)
- [`Knowledge.Mathematics.MixtureVariance`](lean/Knowledge/Mathematics/MixtureVariance.lean) — Mean and variance under two-component mixture (MATHLIB, SHANNON)
- [`Knowledge.Mathematics.AffineFilterComposition`](lean/Knowledge/Mathematics/AffineFilterComposition.lean) — Composition and noncommutation of affine filters (MATHLIB, FADING)
- [`Knowledge.Mathematics.QuadraticPotential`](lean/Knowledge/Mathematics/QuadraticPotential.lean) — Energy differences for one-coordinate binary updates (MATHLIB, HOPFIELD)
- [`Knowledge.Mathematics.FiniteKernelMixtures`](lean/Knowledge/Mathematics/FiniteKernelMixtures.lean) — Finite kernel mixtures and convex expectation bounds (MATHLIB)
- [`Knowledge.ComputerScience.MonoidRecognition`](lean/Knowledge/ComputerScience/MonoidRecognition.lean) — Finite word processing and residual languages (MATHLIB, ANGLUIN)
- [`Knowledge.ComputerScience.GrammarDerivation`](lean/Knowledge/ComputerScience/GrammarDerivation.lean) — Context-closed string rewriting and compositional reachability (MATHLIB)
- [`Knowledge.ComputerScience.ReversibleTransitions`](lean/Knowledge/ComputerScience/ReversibleTransitions.lean) — Reversible computation and information retention (MATHLIB, SHANNON)
- [`Knowledge.ArtificialIntelligence.PredictiveEquivalence`](lean/Knowledge/ArtificialIntelligence/PredictiveEquivalence.lean) — Predictive sufficient statistics over a finite set of queries (MATHLIB, CAUSALSTATE, PREDINFO)
- [`Knowledge.ArtificialIntelligence.ReservoirSeparation`](lean/Knowledge/ArtificialIntelligence/ReservoirSeparation.lean) — Liquid-state inspired distinction between state separation and readout (MATHLIB, LIQUID-STATE)
- [`Knowledge.ArtificialIntelligence.LearningFromConstraints`](lean/Knowledge/ArtificialIntelligence/LearningFromConstraints.lean) — Intersection of feasible parameter sets and incompatible experiences (MATHLIB, NERVA-HORIZON)
- [`Knowledge.ArtificialIntelligence.ReconstructionTradeoff`](lean/Knowledge/ArtificialIntelligence/ReconstructionTradeoff.lean) — Distinguish relevant feature recovery from full reconstruction (MATHLIB, BOTTLENECK-ORIGINAL)
- [`Knowledge.Neurobiology.DisinhibitoryGain`](lean/Knowledge/Neurobiology/DisinhibitoryGain.lean) — Two inhibitory stages and disinhibitory threshold effects (MATHLIB, DISINHIBITION, INHIBITION)
- [`Knowledge.Neurobiology.NormalizationWithBaseline`](lean/Knowledge/Neurobiology/NormalizationWithBaseline.lean) — Divisive normalization with explicit baseline and invariance limits (MATHLIB, NORMALIZATION)
- [`Knowledge.Neurobiology.AdaptiveCentering`](lean/Knowledge/Neurobiology/AdaptiveCentering.lean) — Adaptive stimulus centering and ambiguity of absolute signals (MATHLIB, ADAPTIVE-CODE)
- [`Knowledge.Neurobiology.ReversalPotentialMixture`](lean/Knowledge/Neurobiology/ReversalPotentialMixture.lean) — Two conductance equilibrium as a convex mixture (MATHLIB, COMPENSATION)
- [`Knowledge.Neurobiology.PairedSpikeCovariance`](lean/Knowledge/Neurobiology/PairedSpikeCovariance.lean) — Coincidence statistics versus independent firing marginals (MATHLIB, STDP, TRIPLET)
- [`Knowledge.Neurobiology.HebbianCenteredUpdate`](lean/Knowledge/Neurobiology/HebbianCenteredUpdate.lean) — Hebbian update on centered rates versus uncentered correlations (MATHLIB, SPIKING-ICA, ADAPTIVE-CODE)
- [`Knowledge.Neurobiology.SynapticResourceEquilibrium`](lean/Knowledge/Neurobiology/SynapticResourceEquilibrium.lean) — Repeated depletion and recovery, discrete fixed point (MATHLIB, SHORTTERM, RELEASE-CODE)
- [`Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair`](lean/Knowledge/Neurobiology/DelayedExcitatoryInhibitoryPair.lean) — Two-tap excitatory/inhibitory temporal filter (MATHLIB, DISINHIBITION, FADING)
- [`Knowledge.Neurobiology.DendriticSaturationBranches`](lean/Knowledge/Neurobiology/DendriticSaturationBranches.lean) — Branch saturation and loss of input identity (MATHLIB, DENDRITES)
- [`Knowledge.Neurobiology.SpikeTrainLeakage`](lean/Knowledge/Neurobiology/SpikeTrainLeakage.lean) — Finite train of identical impulses with leak (MATHLIB, FADING, NERVA-CORE)
- [`Knowledge.Neurobiology.GatedConsolidationBalance`](lean/Knowledge/Neurobiology/GatedConsolidationBalance.lean) — Selective consolidation and conserved mass under balanced exchange (MATHLIB, BENNA, TAGGING)
- [`Knowledge.Intelligence.SensorimotorIdentifiability`](lean/Knowledge/Intelligence/SensorimotorIdentifiability.lean) — Distinction by action-conditioned observations (MATHLIB, CHOLLET)
- [`Knowledge.Intelligence.ActionAbstraction`](lean/Knowledge/Intelligence/ActionAbstraction.lean) — Action abstraction preserves success only under target consistency (MATHLIB, CHOLLET, NERVA-FRAME)
- [`Knowledge.Intelligence.CombinatorialBinding`](lean/Knowledge/Intelligence/CombinatorialBinding.lean) — Role-filler binding and order-sensitive reconstruction (MATHLIB, CHOLLET, MIXED-SELECTIVITY)
- [`Knowledge.Consciousness.IndicatorInterventionInvariance`](lean/Knowledge/Consciousness/IndicatorInterventionInvariance.lean) — Operational indicator equality under intervention families (MATHLIB, AI-CONSCIOUSNESS, COGITATE, PCI)
- [`Knowledge.Consciousness.BidirectionalPerturbation`](lean/Knowledge/Consciousness/BidirectionalPerturbation.lean) — Directional causal sensitivities versus aggregate response (MATHLIB, IIT, PCI)
- [`Knowledge.Consciousness.AccessDelay`](lean/Knowledge/Consciousness/AccessDelay.lean) — Operational access deadlines and temporal availability (MATHLIB, GNWT)
- [`Knowledge.Emergence.CellularLocalCausality`](lean/Knowledge/Emergence/CellularLocalCausality.lean) — One-step finite neighborhood and composed causal dependence (MATHLIB, NERVA-FRAME)
- [`Knowledge.Emergence.ConservativeTransportCycle`](lean/Knowledge/Emergence/ConservativeTransportCycle.lean) — Conservative cycle transport and redistribution of local states (MATHLIB, CAUSALMACRO)
- [`Knowledge.Emergence.NonlinearMeanFieldClosure`](lean/Knowledge/Emergence/NonlinearMeanFieldClosure.lean) — Mean-field closure fails in presence of heterogeneity (MATHLIB, AVALANCHES)
- [`Knowledge.CrossDomain.PredictiveLocalityLattice`](lean/Knowledge/CrossDomain/PredictiveLocalityLattice.lean) — Observation refinement preserves predictive sufficiency (MATHLIB, NERVA-COUPLING, CAUSALSTATE)
- [`Knowledge.CrossDomain.AdaptiveCodeAmbiguity`](lean/Knowledge/CrossDomain/AdaptiveCodeAmbiguity.lean) — Centered neural signals cannot recover absolute levels without context (MATHLIB, ADAPTIVE-CODE, NERVA-COUPLING)
- [`Knowledge.CrossDomain.TemporalFilterLocality`](lean/Knowledge/CrossDomain/TemporalFilterLocality.lean) — A balanced temporal filter cannot be reduced to the current input (MATHLIB, FADING, NERVA-COUPLING)
- [`Knowledge.CrossDomain.ResourceMemoryHorizon`](lean/Knowledge/CrossDomain/ResourceMemoryHorizon.lean) — Resource recovery and history-dependent response differences (MATHLIB, SHORTTERM, NERVA-HORIZON)
- [`Knowledge.CrossDomain.DendriticTotalInputLimit`](lean/Knowledge/CrossDomain/DendriticTotalInputLimit.lean) — Branch saturation makes total input insufficient for somatic response (MATHLIB, DENDRITES, NERVA-COUPLING)
- [`Knowledge.CrossDomain.MixtureCodingAmbiguity`](lean/Knowledge/CrossDomain/MixtureCodingAmbiguity.lean) — Population means can hide heterogeneous network responses (MATHLIB, ADAPTIVE-CODE, NERVA-FRAME)
- [`Knowledge.CrossDomain.GateAndConservationLimits`](lean/Knowledge/CrossDomain/GateAndConservationLimits.lean) — Consolidation gate changes convergence but does not prevent external drift (MATHLIB, BENNA, NERVA-HORIZON)
- [`Knowledge.CrossDomain.LanguageStateCapacity`](lean/Knowledge/CrossDomain/LanguageStateCapacity.lean) — Distinguishing suffixes require separable recurrent states (MATHLIB, ANGLUIN, LIQUID-STATE)
- [`Knowledge.Counterexamples.MeanAndReciprocity`](lean/Knowledge/Counterexamples/MeanAndReciprocity.lean) — Identical aggregate indicators, different interaction structure (MATHLIB, PCI, IIT)
- [`Knowledge.Counterexamples.SeparationWithoutReadout`](lean/Knowledge/Counterexamples/SeparationWithoutReadout.lean) — Separation does not guarantee success of a fixed native readout (MATHLIB, LIQUID-STATE, NERVA-FRAME)
- [`Knowledge.OpenProblems.PredictiveGrammarAgenda`](lean/Knowledge/OpenProblems/PredictiveGrammarAgenda.lean) — Open targets for predictive compression, structure and endogenous modulation (MATHLIB, CAUSALSTATE, NERVA-FRAME, NERVA-COUPLING)

## Neue Deklarationen v0.10

### [Knowledge.Foundations.ObservationLattice](lean/Knowledge/Foundations/ObservationLattice.lean)

Ordering observations by information refinement (MATHLIB, NERVA-COUPLING).

- `Knowledge.Foundations.ObservationLattice.Refines` — definition_or_model
- `Knowledge.Foundations.ObservationLattice.refinement_refl` — proof_draft
- `Knowledge.Foundations.ObservationLattice.refinement_trans` — proof_draft
- `Knowledge.Foundations.ObservationLattice.pair_refines_left` — proof_draft
- `Knowledge.Foundations.ObservationLattice.pair_least_refinement` — proof_draft

### [Knowledge.Foundations.IteratedInterventions](lean/Knowledge/Foundations/IteratedInterventions.lean)

Repeated intervention and observational invariants (MATHLIB, NERVA-FRAME).

- `Knowledge.Foundations.IteratedInterventions.repeatStep` — definition_or_model
- `Knowledge.Foundations.IteratedInterventions.repeat_preserves` — proof_draft
- `Knowledge.Foundations.IteratedInterventions.idempotent_repeat` — proof_draft
- `Knowledge.Foundations.IteratedInterventions.observation_unchanged` — proof_draft

### [Knowledge.Mathematics.AbsorbingChains](lean/Knowledge/Mathematics/AbsorbingChains.lean)

Two-state absorbing chain, survival and cumulative hazard (MATHLIB, SHANNON).

- `Knowledge.Mathematics.AbsorbingChains.survival` — definition_or_model
- `Knowledge.Mathematics.AbsorbingChains.absorbed` — definition_or_model
- `Knowledge.Mathematics.AbsorbingChains.survival_succ` — proof_draft
- `Knowledge.Mathematics.AbsorbingChains.survival_nonneg` — proof_draft
- `Knowledge.Mathematics.AbsorbingChains.absorbed_increment` — proof_draft
- `Knowledge.Mathematics.AbsorbingChains.absorbed_monotone_step` — proof_draft

### [Knowledge.Mathematics.CoupledRandomWalk](lean/Knowledge/Mathematics/CoupledRandomWalk.lean)

Biased random-walk single-step moments (MATHLIB, SHANNON).

- `Knowledge.Mathematics.CoupledRandomWalk.drift` — definition_or_model
- `Knowledge.Mathematics.CoupledRandomWalk.stepVariance` — definition_or_model
- `Knowledge.Mathematics.CoupledRandomWalk.second_moment` — proof_draft
- `Knowledge.Mathematics.CoupledRandomWalk.variance_identity` — proof_draft
- `Knowledge.Mathematics.CoupledRandomWalk.variance_bound` — proof_draft
- `Knowledge.Mathematics.CoupledRandomWalk.fair_walk_zero_drift` — proof_draft
- `Knowledge.Mathematics.CoupledRandomWalk.deterministic_zero_variance` — proof_draft

### [Knowledge.Mathematics.MixtureVariance](lean/Knowledge/Mathematics/MixtureVariance.lean)

Mean and variance under two-component mixture (MATHLIB, SHANNON).

- `Knowledge.Mathematics.MixtureVariance.mixtureMean` — definition_or_model
- `Knowledge.Mathematics.MixtureVariance.mixtureVariance` — definition_or_model
- `Knowledge.Mathematics.MixtureVariance.variance_decomposition` — proof_draft
- `Knowledge.Mathematics.MixtureVariance.heterogeneity_cost` — proof_draft
- `Knowledge.Mathematics.MixtureVariance.same_mean_no_extra` — proof_draft

### [Knowledge.Mathematics.AffineFilterComposition](lean/Knowledge/Mathematics/AffineFilterComposition.lean)

Composition and noncommutation of affine filters (MATHLIB, FADING).

- `Knowledge.Mathematics.AffineFilterComposition.filt` — definition_or_model
- `Knowledge.Mathematics.AffineFilterComposition.compose` — proof_draft
- `Knowledge.Mathematics.AffineFilterComposition.order_difference` — proof_draft
- `Knowledge.Mathematics.AffineFilterComposition.commute_iff` — proof_draft

### [Knowledge.Mathematics.QuadraticPotential](lean/Knowledge/Mathematics/QuadraticPotential.lean)

Energy differences for one-coordinate binary updates (MATHLIB, HOPFIELD).

- `Knowledge.Mathematics.QuadraticPotential.energy` — definition_or_model
- `Knowledge.Mathematics.QuadraticPotential.flip_difference` — proof_draft
- `Knowledge.Mathematics.QuadraticPotential.aligned_no_improvement` — proof_draft
- `Knowledge.Mathematics.QuadraticPotential.anti_aligned_flip` — proof_draft

### [Knowledge.Mathematics.FiniteKernelMixtures](lean/Knowledge/Mathematics/FiniteKernelMixtures.lean)

Finite kernel mixtures and convex expectation bounds (MATHLIB).

- `Knowledge.Mathematics.FiniteKernelMixtures.mix` — definition_or_model
- `Knowledge.Mathematics.FiniteKernelMixtures.mix_mass` — proof_draft
- `Knowledge.Mathematics.FiniteKernelMixtures.mix_nonnegative` — proof_draft
- `Knowledge.Mathematics.FiniteKernelMixtures.mix_agreement` — proof_draft

### [Knowledge.ComputerScience.MonoidRecognition](lean/Knowledge/ComputerScience/MonoidRecognition.lean)

Finite word processing and residual languages (MATHLIB, ANGLUIN).

- `Knowledge.ComputerScience.MonoidRecognition.scan` — definition_or_model
- `Knowledge.ComputerScience.MonoidRecognition.Accepts` — definition_or_model
- `Knowledge.ComputerScience.MonoidRecognition.scan_append` — proof_draft
- `Knowledge.ComputerScience.MonoidRecognition.same_state_same_suffix` — proof_draft
- `Knowledge.ComputerScience.MonoidRecognition.distinguishing_suffix_separates` — proof_draft

### [Knowledge.ComputerScience.GrammarDerivation](lean/Knowledge/ComputerScience/GrammarDerivation.lean)

Context-closed string rewriting and compositional reachability (MATHLIB).

- `Knowledge.ComputerScience.GrammarDerivation.Derives` — definition_or_model
- `Knowledge.ComputerScience.GrammarDerivation.context_closed` — proof_draft
- `Knowledge.ComputerScience.GrammarDerivation.independent_substitution` — proof_draft

### [Knowledge.ComputerScience.ReversibleTransitions](lean/Knowledge/ComputerScience/ReversibleTransitions.lean)

Reversible computation and information retention (MATHLIB, SHANNON).

- `Knowledge.ComputerScience.ReversibleTransitions.LeftRecoverable` — definition_or_model
- `Knowledge.ComputerScience.ReversibleTransitions.recoverable_injective` — proof_draft
- `Knowledge.ComputerScience.ReversibleTransitions.collision_prevents_recovery` — proof_draft
- `Knowledge.ComputerScience.ReversibleTransitions.recoverable_composition` — proof_draft

### [Knowledge.ArtificialIntelligence.PredictiveEquivalence](lean/Knowledge/ArtificialIntelligence/PredictiveEquivalence.lean)

Predictive sufficient statistics over a finite set of queries (MATHLIB, CAUSALSTATE, PREDINFO).

- `Knowledge.ArtificialIntelligence.PredictiveEquivalence.PredictivelyEquivalent` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveEquivalence.PredictiveCode` — definition_or_model
- `Knowledge.ArtificialIntelligence.PredictiveEquivalence.predictive_equiv_trans` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveEquivalence.decoder_implies_code` — proof_draft
- `Knowledge.ArtificialIntelligence.PredictiveEquivalence.prediction_witness_separates` — proof_draft

### [Knowledge.ArtificialIntelligence.ReservoirSeparation](lean/Knowledge/ArtificialIntelligence/ReservoirSeparation.lean)

Liquid-state inspired distinction between state separation and readout (MATHLIB, LIQUID-STATE).

- `Knowledge.ArtificialIntelligence.ReservoirSeparation.Separates` — definition_or_model
- `Knowledge.ArtificialIntelligence.ReservoirSeparation.ExactReadout` — definition_or_model
- `Knowledge.ArtificialIntelligence.ReservoirSeparation.readout_requires_separation` — proof_draft
- `Knowledge.ArtificialIntelligence.ReservoirSeparation.separation_preserved_injective` — proof_draft
- `Knowledge.ArtificialIntelligence.ReservoirSeparation.constant_readout_failure` — proof_draft

### [Knowledge.ArtificialIntelligence.LearningFromConstraints](lean/Knowledge/ArtificialIntelligence/LearningFromConstraints.lean)

Intersection of feasible parameter sets and incompatible experiences (MATHLIB, NERVA-HORIZON).

- `Knowledge.ArtificialIntelligence.LearningFromConstraints.Feasible` — definition_or_model
- `Knowledge.ArtificialIntelligence.LearningFromConstraints.more_tasks_shrink` — proof_draft
- `Knowledge.ArtificialIntelligence.LearningFromConstraints.union_feasible` — proof_draft
- `Knowledge.ArtificialIntelligence.LearningFromConstraints.incompatible_no_joint` — proof_draft

### [Knowledge.ArtificialIntelligence.ReconstructionTradeoff](lean/Knowledge/ArtificialIntelligence/ReconstructionTradeoff.lean)

Distinguish relevant feature recovery from full reconstruction (MATHLIB, BOTTLENECK-ORIGINAL).

- `Knowledge.ArtificialIntelligence.ReconstructionTradeoff.Recovers` — definition_or_model
- `Knowledge.ArtificialIntelligence.ReconstructionTradeoff.recovery_composes` — proof_draft
- `Knowledge.ArtificialIntelligence.ReconstructionTradeoff.full_recovery_implies_feature` — proof_draft
- `Knowledge.ArtificialIntelligence.ReconstructionTradeoff.feature_collision_bound` — proof_draft

### [Knowledge.Neurobiology.DisinhibitoryGain](lean/Knowledge/Neurobiology/DisinhibitoryGain.lean)

Two inhibitory stages and disinhibitory threshold effects (MATHLIB, DISINHIBITION, INHIBITION).

- `Knowledge.Neurobiology.DisinhibitoryGain.inhibitory` — definition_or_model
- `Knowledge.Neurobiology.DisinhibitoryGain.output` — definition_or_model
- `Knowledge.Neurobiology.DisinhibitoryGain.inhibition_decreases` — proof_draft
- `Knowledge.Neurobiology.DisinhibitoryGain.disinhibition_increases_output` — proof_draft
- `Knowledge.Neurobiology.DisinhibitoryGain.full_release` — proof_draft
- `Knowledge.Neurobiology.DisinhibitoryGain.release_witness` — proof_draft

### [Knowledge.Neurobiology.NormalizationWithBaseline](lean/Knowledge/Neurobiology/NormalizationWithBaseline.lean)

Divisive normalization with explicit baseline and invariance limits (MATHLIB, NORMALIZATION).

- `Knowledge.Neurobiology.NormalizationWithBaseline.response` — definition_or_model
- `Knowledge.Neurobiology.NormalizationWithBaseline.scale_invariant_zero_baseline` — proof_draft
- `Knowledge.Neurobiology.NormalizationWithBaseline.baseline_breaks_scaling` — proof_draft
- `Knowledge.Neurobiology.NormalizationWithBaseline.competition_derivative_free` — proof_draft

### [Knowledge.Neurobiology.AdaptiveCentering](lean/Knowledge/Neurobiology/AdaptiveCentering.lean)

Adaptive stimulus centering and ambiguity of absolute signals (MATHLIB, ADAPTIVE-CODE).

- `Knowledge.Neurobiology.AdaptiveCentering.centerStep` — definition_or_model
- `Knowledge.Neurobiology.AdaptiveCentering.centered` — definition_or_model
- `Knowledge.Neurobiology.AdaptiveCentering.offset_equivariance` — proof_draft
- `Knowledge.Neurobiology.AdaptiveCentering.centered_shift_invariant` — proof_draft
- `Knowledge.Neurobiology.AdaptiveCentering.repeated_stimulus_residual` — proof_draft
- `Knowledge.Neurobiology.AdaptiveCentering.same_centered_distinct_input` — proof_draft

### [Knowledge.Neurobiology.ReversalPotentialMixture](lean/Knowledge/Neurobiology/ReversalPotentialMixture.lean)

Two conductance equilibrium as a convex mixture (MATHLIB, COMPENSATION).

- `Knowledge.Neurobiology.ReversalPotentialMixture.equilibrium` — definition_or_model
- `Knowledge.Neurobiology.ReversalPotentialMixture.equal_reversals` — proof_draft
- `Knowledge.Neurobiology.ReversalPotentialMixture.between_reversals` — proof_draft
- `Knowledge.Neurobiology.ReversalPotentialMixture.swap_conductances` — proof_draft

### [Knowledge.Neurobiology.PairedSpikeCovariance](lean/Knowledge/Neurobiology/PairedSpikeCovariance.lean)

Coincidence statistics versus independent firing marginals (MATHLIB, STDP, TRIPLET).

- `Knowledge.Neurobiology.PairedSpikeCovariance.covariance` — definition_or_model
- `Knowledge.Neurobiology.PairedSpikeCovariance.independent_zero` — proof_draft
- `Knowledge.Neurobiology.PairedSpikeCovariance.same_marginals_different_coincidence` — proof_draft
- `Knowledge.Neurobiology.PairedSpikeCovariance.positive_correlation_excess` — proof_draft
- `Knowledge.Neurobiology.PairedSpikeCovariance.covariance_under_complement` — proof_draft

### [Knowledge.Neurobiology.HebbianCenteredUpdate](lean/Knowledge/Neurobiology/HebbianCenteredUpdate.lean)

Hebbian update on centered rates versus uncentered correlations (MATHLIB, SPIKING-ICA, ADAPTIVE-CODE).

- `Knowledge.Neurobiology.HebbianCenteredUpdate.update` — definition_or_model
- `Knowledge.Neurobiology.HebbianCenteredUpdate.offset_invariant` — proof_draft
- `Knowledge.Neurobiology.HebbianCenteredUpdate.baseline_no_update` — proof_draft
- `Knowledge.Neurobiology.HebbianCenteredUpdate.opposite_deviation_depression` — proof_draft
- `Knowledge.Neurobiology.HebbianCenteredUpdate.two_sample_common_baseline` — proof_draft

### [Knowledge.Neurobiology.SynapticResourceEquilibrium](lean/Knowledge/Neurobiology/SynapticResourceEquilibrium.lean)

Repeated depletion and recovery, discrete fixed point (MATHLIB, SHORTTERM, RELEASE-CODE).

- `Knowledge.Neurobiology.SynapticResourceEquilibrium.step` — definition_or_model
- `Knowledge.Neurobiology.SynapticResourceEquilibrium.fixedResource` — definition_or_model
- `Knowledge.Neurobiology.SynapticResourceEquilibrium.fixed_point` — proof_draft
- `Knowledge.Neurobiology.SynapticResourceEquilibrium.difference_contract` — proof_draft
- `Knowledge.Neurobiology.SynapticResourceEquilibrium.full_recovery` — proof_draft
- `Knowledge.Neurobiology.SynapticResourceEquilibrium.resource_interval` — proof_draft

### [Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair](lean/Knowledge/Neurobiology/DelayedExcitatoryInhibitoryPair.lean)

Two-tap excitatory/inhibitory temporal filter (MATHLIB, DISINHIBITION, FADING).

- `Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair.response` — definition_or_model
- `Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair.constant_response` — proof_draft
- `Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair.balanced_suppresses_constant` — proof_draft
- `Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair.balanced_detects_change` — proof_draft
- `Knowledge.Neurobiology.DelayedExcitatoryInhibitoryPair.onset_offset_opposite` — proof_draft

### [Knowledge.Neurobiology.DendriticSaturationBranches](lean/Knowledge/Neurobiology/DendriticSaturationBranches.lean)

Branch saturation and loss of input identity (MATHLIB, DENDRITES).

- `Knowledge.Neurobiology.DendriticSaturationBranches.branch` — definition_or_model
- `Knowledge.Neurobiology.DendriticSaturationBranches.soma` — definition_or_model
- `Knowledge.Neurobiology.DendriticSaturationBranches.saturated_branch` — proof_draft
- `Knowledge.Neurobiology.DendriticSaturationBranches.branch_bounded` — proof_draft
- `Knowledge.Neurobiology.DendriticSaturationBranches.two_branch_sum_not_total_saturation` — proof_draft

### [Knowledge.Neurobiology.SpikeTrainLeakage](lean/Knowledge/Neurobiology/SpikeTrainLeakage.lean)

Finite train of identical impulses with leak (MATHLIB, FADING, NERVA-CORE).

- `Knowledge.Neurobiology.SpikeTrainLeakage.trace` — definition_or_model
- `Knowledge.Neurobiology.SpikeTrainLeakage.geometric_identity` — proof_draft
- `Knowledge.Neurobiology.SpikeTrainLeakage.no_leak_accumulation` — proof_draft
- `Knowledge.Neurobiology.SpikeTrainLeakage.nonnegative_trace` — proof_draft

### [Knowledge.Neurobiology.GatedConsolidationBalance](lean/Knowledge/Neurobiology/GatedConsolidationBalance.lean)

Selective consolidation and conserved mass under balanced exchange (MATHLIB, BENNA, TAGGING).

- `Knowledge.Neurobiology.GatedConsolidationBalance.fast` — definition_or_model
- `Knowledge.Neurobiology.GatedConsolidationBalance.slow` — definition_or_model
- `Knowledge.Neurobiology.GatedConsolidationBalance.gated_conservation` — proof_draft
- `Knowledge.Neurobiology.GatedConsolidationBalance.gate_closed` — proof_draft
- `Knowledge.Neurobiology.GatedConsolidationBalance.difference_step` — proof_draft
- `Knowledge.Neurobiology.GatedConsolidationBalance.impulse_changes_invariant` — proof_draft

### [Knowledge.Intelligence.SensorimotorIdentifiability](lean/Knowledge/Intelligence/SensorimotorIdentifiability.lean)

Distinction by action-conditioned observations (MATHLIB, CHOLLET).

- `Knowledge.Intelligence.SensorimotorIdentifiability.Indistinguishable` — definition_or_model
- `Knowledge.Intelligence.SensorimotorIdentifiability.PassiveAmbiguity` — definition_or_model
- `Knowledge.Intelligence.SensorimotorIdentifiability.action_witness` — proof_draft
- `Knowledge.Intelligence.SensorimotorIdentifiability.no_action_decoder` — proof_draft

### [Knowledge.Intelligence.ActionAbstraction](lean/Knowledge/Intelligence/ActionAbstraction.lean)

Action abstraction preserves success only under target consistency (MATHLIB, CHOLLET, NERVA-FRAME).

- `Knowledge.Intelligence.ActionAbstraction.ActionSound` — definition_or_model
- `Knowledge.Intelligence.ActionAbstraction.action_refinement` — proof_draft
- `Knowledge.Intelligence.ActionAbstraction.invalid_abstraction` — proof_draft

### [Knowledge.Intelligence.CombinatorialBinding](lean/Knowledge/Intelligence/CombinatorialBinding.lean)

Role-filler binding and order-sensitive reconstruction (MATHLIB, CHOLLET, MIXED-SELECTIVITY).

- `Knowledge.Intelligence.CombinatorialBinding.bind` — definition_or_model
- `Knowledge.Intelligence.CombinatorialBinding.forgetOrder` — definition_or_model
- `Knowledge.Intelligence.CombinatorialBinding.binding_injective` — proof_draft
- `Knowledge.Intelligence.CombinatorialBinding.sum_loses_roles` — proof_draft
- `Knowledge.Intelligence.CombinatorialBinding.role_collision` — proof_draft

### [Knowledge.Consciousness.IndicatorInterventionInvariance](lean/Knowledge/Consciousness/IndicatorInterventionInvariance.lean)

Operational indicator equality under intervention families (MATHLIB, AI-CONSCIOUSNESS, COGITATE, PCI).

- `Knowledge.Consciousness.IndicatorInterventionInvariance.SameProfile` — definition_or_model
- `Knowledge.Consciousness.IndicatorInterventionInvariance.Identifies` — definition_or_model
- `Knowledge.Consciousness.IndicatorInterventionInvariance.no_profile_identification` — proof_draft
- `Knowledge.Consciousness.IndicatorInterventionInvariance.full_profile_extensional` — proof_draft

### [Knowledge.Consciousness.BidirectionalPerturbation](lean/Knowledge/Consciousness/BidirectionalPerturbation.lean)

Directional causal sensitivities versus aggregate response (MATHLIB, IIT, PCI).

- `Knowledge.Consciousness.BidirectionalPerturbation.totalResponse` — definition_or_model
- `Knowledge.Consciousness.BidirectionalPerturbation.reciprocal` — definition_or_model
- `Knowledge.Consciousness.BidirectionalPerturbation.same_total_different_reciprocity` — proof_draft
- `Knowledge.Consciousness.BidirectionalPerturbation.reciprocal_swap` — proof_draft
- `Knowledge.Consciousness.BidirectionalPerturbation.total_nonnegative` — proof_draft

### [Knowledge.Consciousness.AccessDelay](lean/Knowledge/Consciousness/AccessDelay.lean)

Operational access deadlines and temporal availability (MATHLIB, GNWT).

- `Knowledge.Consciousness.AccessDelay.Available` — definition_or_model
- `Knowledge.Consciousness.AccessDelay.deadline_monotone` — proof_draft
- `Knowledge.Consciousness.AccessDelay.serial_delays` — proof_draft
- `Knowledge.Consciousness.AccessDelay.stored_but_unavailable` — proof_draft

### [Knowledge.Emergence.CellularLocalCausality](lean/Knowledge/Emergence/CellularLocalCausality.lean)

One-step finite neighborhood and composed causal dependence (MATHLIB, NERVA-FRAME).

- `Knowledge.Emergence.CellularLocalCausality.Local` — definition_or_model
- `Knowledge.Emergence.CellularLocalCausality.twoHop` — definition_or_model
- `Knowledge.Emergence.CellularLocalCausality.local_composition` — proof_draft
- `Knowledge.Emergence.CellularLocalCausality.two_hop_contains` — proof_draft

### [Knowledge.Emergence.ConservativeTransportCycle](lean/Knowledge/Emergence/ConservativeTransportCycle.lean)

Conservative cycle transport and redistribution of local states (MATHLIB, CAUSALMACRO).

- `Knowledge.Emergence.ConservativeTransportCycle.advance` — definition_or_model
- `Knowledge.Emergence.ConservativeTransportCycle.conserved_sum` — proof_draft
- `Knowledge.Emergence.ConservativeTransportCycle.equal_flux_fixed` — proof_draft
- `Knowledge.Emergence.ConservativeTransportCycle.conserved_but_reallocated` — proof_draft

### [Knowledge.Emergence.NonlinearMeanFieldClosure](lean/Knowledge/Emergence/NonlinearMeanFieldClosure.lean)

Mean-field closure fails in presence of heterogeneity (MATHLIB, AVALANCHES).

- `Knowledge.Emergence.NonlinearMeanFieldClosure.mean` — definition_or_model
- `Knowledge.Emergence.NonlinearMeanFieldClosure.meanSquared` — definition_or_model
- `Knowledge.Emergence.NonlinearMeanFieldClosure.closure_residual` — proof_draft
- `Knowledge.Emergence.NonlinearMeanFieldClosure.nonlinear_mean_gap` — proof_draft
- `Knowledge.Emergence.NonlinearMeanFieldClosure.identical_mean_different_next` — proof_draft

### [Knowledge.CrossDomain.PredictiveLocalityLattice](lean/Knowledge/CrossDomain/PredictiveLocalityLattice.lean)

Observation refinement preserves predictive sufficiency (MATHLIB, NERVA-COUPLING, CAUSALSTATE).

- `Knowledge.CrossDomain.PredictiveLocalityLattice.refinement_preserves_prediction` — proof_draft
- `Knowledge.CrossDomain.PredictiveLocalityLattice.shared_observation_obstruction` — proof_draft

### [Knowledge.CrossDomain.AdaptiveCodeAmbiguity](lean/Knowledge/CrossDomain/AdaptiveCodeAmbiguity.lean)

Centered neural signals cannot recover absolute levels without context (MATHLIB, ADAPTIVE-CODE, NERVA-COUPLING).

- `Knowledge.CrossDomain.AdaptiveCodeAmbiguity.centered_absolute_impossible` — proof_draft
- `Knowledge.CrossDomain.AdaptiveCodeAmbiguity.baseline_restores_absolute` — proof_draft

### [Knowledge.CrossDomain.TemporalFilterLocality](lean/Knowledge/CrossDomain/TemporalFilterLocality.lean)

A balanced temporal filter cannot be reduced to the current input (MATHLIB, FADING, NERVA-COUPLING).

- `Knowledge.CrossDomain.TemporalFilterLocality.current_input_insufficient` — proof_draft
- `Knowledge.CrossDomain.TemporalFilterLocality.temporal_difference_sufficient` — proof_draft

### [Knowledge.CrossDomain.ResourceMemoryHorizon](lean/Knowledge/CrossDomain/ResourceMemoryHorizon.lean)

Resource recovery and history-dependent response differences (MATHLIB, SHORTTERM, NERVA-HORIZON).

- `Knowledge.CrossDomain.ResourceMemoryHorizon.full_recovery_erases_resource_difference` — proof_draft
- `Knowledge.CrossDomain.ResourceMemoryHorizon.partial_recovery_retains_difference` — proof_draft

### [Knowledge.CrossDomain.DendriticTotalInputLimit](lean/Knowledge/CrossDomain/DendriticTotalInputLimit.lean)

Branch saturation makes total input insufficient for somatic response (MATHLIB, DENDRITES, NERVA-COUPLING).

- `Knowledge.CrossDomain.DendriticTotalInputLimit.total_input_insufficient` — proof_draft
- `Knowledge.CrossDomain.DendriticTotalInputLimit.branch_outputs_sufficient` — proof_draft

### [Knowledge.CrossDomain.MixtureCodingAmbiguity](lean/Knowledge/CrossDomain/MixtureCodingAmbiguity.lean)

Population means can hide heterogeneous network responses (MATHLIB, ADAPTIVE-CODE, NERVA-FRAME).

- `Knowledge.CrossDomain.MixtureCodingAmbiguity.equal_mix_mean_square` — proof_draft
- `Knowledge.CrossDomain.MixtureCodingAmbiguity.hidden_variance` — proof_draft
- `Knowledge.CrossDomain.MixtureCodingAmbiguity.mean_closure_requires_homogeneity` — proof_draft

### [Knowledge.CrossDomain.GateAndConservationLimits](lean/Knowledge/CrossDomain/GateAndConservationLimits.lean)

Consolidation gate changes convergence but does not prevent external drift (MATHLIB, BENNA, NERVA-HORIZON).

- `Knowledge.CrossDomain.GateAndConservationLimits.conservation_not_invariant_under_learning` — proof_draft
- `Knowledge.CrossDomain.GateAndConservationLimits.gate_can_erase_difference` — proof_draft

### [Knowledge.CrossDomain.LanguageStateCapacity](lean/Knowledge/CrossDomain/LanguageStateCapacity.lean)

Distinguishing suffixes require separable recurrent states (MATHLIB, ANGLUIN, LIQUID-STATE).

- `Knowledge.CrossDomain.LanguageStateCapacity.word_collision_unlearnable_by_fixed_readout` — proof_draft
- `Knowledge.CrossDomain.LanguageStateCapacity.required_states_injective` — proof_draft

### [Knowledge.Counterexamples.MeanAndReciprocity](lean/Knowledge/Counterexamples/MeanAndReciprocity.lean)

Identical aggregate indicators, different interaction structure (MATHLIB, PCI, IIT).

- `Knowledge.Counterexamples.MeanAndReciprocity.scalar_indicator_not_reciprocity` — proof_draft

### [Knowledge.Counterexamples.SeparationWithoutReadout](lean/Knowledge/Counterexamples/SeparationWithoutReadout.lean)

Separation does not guarantee success of a fixed native readout (MATHLIB, LIQUID-STATE, NERVA-FRAME).

- `Knowledge.Counterexamples.SeparationWithoutReadout.identity_separates_but_constant_fails` — proof_draft

### [Knowledge.OpenProblems.PredictiveGrammarAgenda](lean/Knowledge/OpenProblems/PredictiveGrammarAgenda.lean)

Open targets for predictive compression, structure and endogenous modulation (MATHLIB, CAUSALSTATE, NERVA-FRAME, NERVA-COUPLING).

- `Knowledge.OpenProblems.PredictiveGrammarAgenda.PredictiveCompressionTarget` — open_proposition
- `Knowledge.OpenProblems.PredictiveGrammarAgenda.NativeGrammarTarget` — open_proposition
- `Knowledge.OpenProblems.PredictiveGrammarAgenda.ContextAdaptiveRecallTarget` — open_proposition
- `Knowledge.OpenProblems.PredictiveGrammarAgenda.StablePlasticityTarget` — open_proposition
