//! LR-0084. Compile this harness from check_contact_budget.py, using
//! the graph constructor of the original Rust regression tests.
include!(env!("BUDGET_FIXTURE"));

fn emit(label: &str, values: &[f32]) {
    print!("ROW {label}");
    for &w in values {
        print!(" {:.17e}", f64::from(w));
    }
    println!();
}

// A zero end budget says nothing about an impulse already travelling.
// Apply the same zero limit either before or after emission at 1000 µs.
fn reaches_target(cut_at: u64) -> bool {
    let mut run = graph();
    run.schedule_external_input(SimTime(1000), NeuronId(0), 1.5)
        .unwrap();
    run.run_until(SimTime(cut_at)).unwrap();
    BudgetSide::Outgoing
        .apply(&mut run, &[limit(0, 0., 0.)])
        .unwrap();
    assert_eq!(amounts(&run)[..2], [0., 0.]);
    run.run_until(SimTime(2600)).unwrap();
    run.drain_event_log().into_events().iter().any(|e| {
        matches!(e, ObservationEvent::SpikeEmitted(spike)
            if spike.neuron_id == NeuronId(1) && spike.time == SimTime(2500))
    })
}

fn main() {
    assert!(!reaches_target(900));
    assert!(reaches_target(1100));
    for cents in 0..=150 {
        let mut s = graph();
        let budget = [limit(0, f64::from(cents) / 100., 0.)];
        BudgetSide::Outgoing.apply(&mut s, &budget).unwrap();
        let row = amounts(&s);
        emit(&format!("cap{cents}"), &row[..2]);
        assert_eq!(
            BudgetSide::Outgoing.apply(&mut s, &budget).unwrap().changed,
            0
        );
    }
    let mut incoming = graph();
    BudgetSide::Incoming
        .apply(&mut incoming, &[limit(1, 0.75, 0.)])
        .unwrap();
    let row = amounts(&incoming);
    // Polarity is an attribute of the presynaptic neuron in Rust.
    assert_eq!(
        incoming.network().neuron(NeuronId(2)).unwrap().polarity(),
        Polarity::Inhibitory
    );
    emit("incoming", &[row[0], -row[2]]);
    let mut kept = graph();
    let limits = [limit(0, 1.125, 0.625), limit(2, 0., 0.), limit(4, 0., 1.)];
    BudgetSide::Outgoing.apply(&mut kept, &limits).unwrap();
    let row = amounts(&kept);
    emit("kept", &row[..2]);
    emit("zero", &[-row[2]]);
    emit("empty", &[]);
    let mut grown = graph();
    let limits = [limit(0, 1.5, 0.)];
    BudgetSide::Outgoing.apply(&mut grown, &limits).unwrap();
    emit("before", &amounts(&grown)[..2]);
    grown
        .add_synapse(
            Synapse::new(
                SynapseId(10),
                NeuronId(0),
                NeuronId(4),
                Weight::new(0.5).unwrap(),
                100,
                true,
            )
            .unwrap(),
        )
        .unwrap();
    BudgetSide::Outgoing.apply(&mut grown, &limits).unwrap();
    let row = amounts(&grown);
    emit("grown", &[row[0], row[1], row[5]]);
    // Nonplastic and disabled contacts are protected at full magnitude.
    let mut fixed = graph();
    BudgetSide::Outgoing
        .apply(&mut fixed, &[limit(3, 0.5, 0.)])
        .unwrap();
    emit("fixed", &amounts(&fixed)[3..5]);
    assert!(
        BudgetSide::Outgoing
            .apply(&mut fixed, &[limit(3, 0.49, 0.)])
            .is_err()
    );
}
