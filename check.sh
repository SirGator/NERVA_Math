#!/usr/bin/env bash
# Prüft die NERVA-Regeln, den Forschungsbereich und die Wissensbibliothek.
#
# Voraussetzung: elan mit der Toolchain aus `lean-toolchain`
# (leanprover/lean4:v4.36.0) sowie ein einmalig ausgeführtes `lake update`.
set -euo pipefail

cd "$(dirname "$0")"

export PATH="${HOME}/.elan/bin:${PATH}"

if ! command -v lake >/dev/null 2>&1; then
  echo "lake nicht gefunden. Bitte elan installieren:" >&2
  echo "  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh" >&2
  exit 1
fi

echo "== Übersetze NERVA, Token, Research, Knowledge und Reference =="
lake --log-level=error build NERVA Token Research Knowledge:elabArts Reference NERVAKnowledge:elabArts

echo "== Prüfe die NERVA-Beweistests =="
lake --log-level=error test
lake env lean -DwarningAsError=true research/validation/CheckJoint.lean
lake env lean -DwarningAsError=true research/validation/CheckGeneralization.lean
lake env lean -DwarningAsError=true research/validation/CheckMorphogenesis.lean
lake env lean -DwarningAsError=true research/validation/CheckPerception.lean
lake env lean -DwarningAsError=true research/validation/CheckMonocularParallax.lean
lake env lean -DwarningAsError=true research/validation/CheckYawAmbiguity.lean
lake env lean -DwarningAsError=true research/validation/CheckSymmetricParallax.lean
lake env lean -DwarningAsError=true research/validation/CheckStepTransfer.lean
lake env lean -DwarningAsError=true research/validation/CheckArrivalBins.lean
lake env lean -DwarningAsError=true research/validation/CheckRetinalOffset.lean
lake env lean -DwarningAsError=true research/validation/CheckSensoryAdaptation.lean
lake env lean -DwarningAsError=true research/validation/CheckRelay.lean
lake env lean -DwarningAsError=true research/validation/CheckLateral.lean
lake env lean -DwarningAsError=true research/validation/CheckRateControl.lean
lake env lean -DwarningAsError=true research/validation/CheckPulseIntegration.lean
lake env lean -DwarningAsError=true research/validation/CheckEnsembleContext.lean
lake env lean -DwarningAsError=true research/validation/CheckScaling.lean
lake env lean -DwarningAsError=true research/validation/CheckCapacityAudit.lean
lake env lean -DwarningAsError=true research/validation/CheckDeltaRead.lean
lake env lean -DwarningAsError=true research/validation/CheckTemporal.lean
lake env lean -DwarningAsError=true research/validation/CheckAllometry.lean
lake env lean -DwarningAsError=true research/validation/CheckAESM.lean
lake env lean -DwarningAsError=true research/validation/CheckConductionSymmetry.lean
printf "%s\n" "8 1 0 0 16 0 16 0 16 128 16 128 16 128 16 128 16 128 16 128" | lake env lean -DwarningAsError=true --run research/validation/ReplayAESM.lean
lake env lean -DwarningAsError=true research/validation/CheckSelectivity.lean
python3 -c 'print(8,0,0,1,0,1,0,1,1,*([1,2]*18),1,2,1,2,1,2,1,0,0,1,0)' | lake env lean -DwarningAsError=true --run research/validation/ReplaySelectivity.lean
lake env lean -DwarningAsError=true research/validation/CheckRegulation.lean
printf "%s\n" "5 2 24 3 6 1 3 2 1 2 3" "8 0 0 1 0 1 0 1 2 1 2 1 2 1 2 0 0 1 0 1 2 1 2 1 1 2 2 0 0 1 1 2 0" |
  lake env lean -DwarningAsError=true --run research/validation/ReplayRegulation.lean
lake env lean -DwarningAsError=true research/validation/CheckLadder.lean
lake env lean -DwarningAsError=true research/validation/CheckLinkStudy.lean
lake env lean -DwarningAsError=true research/validation/CheckLocalDynamics.lean
lake env lean -DwarningAsError=true research/validation/CheckIntegrated.lean
lake env lean -DwarningAsError=true research/validation/CheckActionChoice.lean
lake env lean -DwarningAsError=true research/validation/CheckActionCopy.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorRace.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorInput.lean
lake env lean -DwarningAsError=true research/validation/CheckPairedTiming.lean
lake env lean -DwarningAsError=true research/validation/CheckQuorumInterference.lean
lake env lean -DwarningAsError=true research/validation/CheckActionExposure.lean
lake env lean -DwarningAsError=true research/validation/CheckArrivalLearning.lean
lake env lean -DwarningAsError=true research/validation/CheckAbsentEvidence.lean
lake env lean -DwarningAsError=true research/validation/CheckSensoryTimeout.lean
lake env lean -DwarningAsError=true research/validation/CheckBoundedRecovery.lean
printf "%s\n" "a a 1" "a a 0" "a a 0" "a a 0" "a a 0" "a b 1" "b b 0" |
  lake env lean -DwarningAsError=true --run research/validation/ReplayBoundedRecovery.lean
lake env lean -DwarningAsError=true research/validation/CheckCameraEndpoint.lean
lake env lean -DwarningAsError=true research/validation/CheckRecencyLatency.lean
lake env lean -DwarningAsError=true research/validation/CheckRecencySupport.lean
lake env lean -DwarningAsError=true research/validation/CheckEffectProtection.lean
lake env lean -DwarningAsError=true research/validation/CheckDirectedReturn.lean
lake env lean -DwarningAsError=true research/validation/CheckOpponentArbitration.lean
lake env lean -DwarningAsError=true research/validation/CheckBalancedMotor.lean
lake env lean -DwarningAsError=true research/validation/CheckConditioning.lean
lake env lean -DwarningAsError=true research/validation/CheckContextData.lean
lake env lean -DwarningAsError=true research/validation/CheckChoiceData.lean
python3 research/validation/check_local_dynamics.py
python3 -c 'print(256,*([0]*16),1,1,1,1,*([0]*12),*([1,1,0,1]+[0]*12)*4)' |
  lake env lean -DwarningAsError=true --run research/validation/ReplayLadder.lean
lake env lean -DwarningAsError=true research/validation/CheckLearnedBinding.lean
lake env lean -DwarningAsError=true research/validation/CheckTemporalBinding.lean
lake env lean -DwarningAsError=true research/validation/CheckSpatialTissueMotor.lean
lake env lean -DwarningAsError=true research/validation/CheckDirectedTissueGrowth.lean
lake env lean -DwarningAsError=true research/validation/CheckAutonomousAcquisition.lean
lake env lean -DwarningAsError=true research/validation/CheckVoltageGatedInput.lean
lake env lean -DwarningAsError=true research/validation/CheckRadialTissueGrowth.lean

echo "== Prüfe die GUI-Skalierung und die exportierten Programme =="
lake env lean research/validation/CheckMillion.lean
lake env lean research/validation/CheckDiscoveryScaling.lean
lake env lean research/validation/CheckRevision.lean
lake env lean research/validation/CheckCycles.lean
lake env lean research/validation/CheckMotor.lean
lake env lean research/validation/CheckCoding.lean
lake env lean research/validation/CheckGraph.lean
lake env lean research/validation/CheckObservation.lean
lake env lean -DwarningAsError=true research/validation/CheckSensoryGrowth.lean
lake env lean -DwarningAsError=true research/validation/CheckSensoryInformation.lean
lake env lean research/validation/CheckGrounding.lean
lake env lean -DwarningAsError=true research/validation/CheckFileDisclosure.lean
lake env lean -DwarningAsError=true research/validation/CheckDelayedReadout.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorMass.lean
lake env lean -DwarningAsError=true research/validation/CheckVisualAffinity.lean
lake env lean -DwarningAsError=true research/validation/CheckSocialTransfer.lean
lake env lean -DwarningAsError=true research/validation/CheckPacedFork.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorRest.lean
lake env lean -DwarningAsError=true research/validation/CheckGlyphContrast.lean
lake env lean -DwarningAsError=true research/validation/CheckLearningThreshold.lean
lake env lean -DwarningAsError=true research/validation/CheckFileChoice.lean
lake env lean -DwarningAsError=true research/validation/CheckIntrinsicMotivation.lean
lake env lean -DwarningAsError=true research/validation/CheckHabituationContrast.lean
lake env lean -DwarningAsError=true research/validation/CheckHundredMillion.lean
lake env lean -DwarningAsError=true research/validation/CheckScaleTransfer.lean
lake env lean -DwarningAsError=true research/validation/CheckPackedClocks.lean
lake env lean -DwarningAsError=true research/validation/CheckAffineRing.lean
lake env lean -DwarningAsError=true research/validation/CheckAffineDepth.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorWidth.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalKeys.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalScale.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalBalance.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalHistory.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalVisibility.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalContrast.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalBound.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalChange.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalRefractory.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalPooling.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalPreview.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalCoverage.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalCoincidence.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalCopyBudget.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalCopyContrast.lean
lake env lean -DwarningAsError=true research/validation/CheckTerminalRegulation.lean
lake env lean -DwarningAsError=true research/validation/CheckGrowthChoice.lean
lake env lean -DwarningAsError=true research/validation/CheckSensoryCorrection.lean
lake env lean research/validation/CheckPairedMotor.lean
lake env lean research/validation/CheckEchoMargin.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoRetention.lean
lake env lean -DwarningAsError=true research/validation/CheckMotorChain.lean
lake env lean -DwarningAsError=true research/validation/CheckContextScale.lean
lake env lean -DwarningAsError=true research/validation/CheckPromptedSequence.lean
lake env lean -DwarningAsError=true research/validation/CheckCommandEffects.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoFeedback.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoOrder.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoSpacing.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoDose.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoCursor.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoCounter.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoMixed.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoField.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoMarker.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoDelay.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoRepeat.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoSham.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoStop.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoRevision.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoContrast.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoWeave.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoGrid.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoSpan.lean
lake env lean -DwarningAsError=true research/validation/CheckEchoFork.lean
lake env lean research/validation/CheckDelayedObservation.lean
lake env lean research/validation/CheckLab.lean
python3 research/validation/check_discovery.py

proof_paths=(src Token Token.lean research/lean research/validation knowledge/lean reference/lean tests/lean)
echo "== Prüfe, dass kein 'sorry' oder 'admit' enthalten ist =="
if grep -rn --include='*.lean' -E '\bsorry\b|\badmit\b' "${proof_paths[@]}"; then
  echo "Unvollständige Beweise gefunden." >&2
  exit 1
fi

echo "== Prüfe, dass keine Axiome deklariert wurden =="
if grep -rn --include='*.lean' -E '^[[:space:]]*axiom[[:space:]]' "${proof_paths[@]}"; then
  echo "Es wurden Axiome deklariert. Das ist nicht erlaubt." >&2
  exit 1
fi

echo "== Prüfe, dass alle zitierten Lean-Namen auflösbar sind =="
python3 research/validation/check_names.py

echo "== Prüfe die internen Verweise der Forschungsdokumentation =="
python3 research/validation/check_links.py

echo "== Prüfe die mathematische Wissenskarte =="
python3 research/validation/check_catalog.py

echo "OK"
