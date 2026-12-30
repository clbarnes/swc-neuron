use swc_neuron::{
    parse_swc_lines, parse_swc_lines_with_precision, AnyStructure, AnySwc, SampleParseError,
    SwcLine, SwcLines, SwcNeuron, SwcSample,
};

type SingleSwc = SwcNeuron<AnyStructure, String, f32>;

#[test]
fn single_precision_survives_sorting_mapping_and_round_trip() {
    let input = b"20 3 1.25 -2.5 3e-1 0.125 10\n10 1 0 0 0 1 -1\n";
    let neuron = SingleSwc::from_reader(&input[..]).unwrap();
    let sorted = neuron.sort_topo(true).unwrap();
    let mapped: SingleSwc = sorted
        .try_map_header(|_| Ok::<_, std::io::Error>(Some("test".into())))
        .unwrap()
        .try_map_structure(|s| Ok::<_, std::io::Error>(*s))
        .unwrap();
    let mut output = Vec::new();
    mapped.to_writer(&mut output).unwrap();
    let parsed = SingleSwc::from_reader(output.as_slice()).unwrap();
    parsed.validate(true).unwrap();
    let child = parsed.samples[1];
    assert_eq!(child.parent_id, Some(1));
    assert_eq!(
        (child.x, child.y, child.z, child.radius),
        (1.25_f32, -2.5, 0.3, 0.125)
    );
}

#[test]
fn default_and_single_precision_parse_directly() {
    // The first integer above 2^24 is exactly representable only in f64.
    let input = &b"1 1 16777217 0 0 1 -1\n"[..];
    let default = AnySwc::from_reader(input).unwrap();
    assert_eq!(default.samples[0].x, 16777217_f64);
    let mut lines = parse_swc_lines::<_, AnyStructure>(input);
    assert!(matches!(lines.next(), Some(Ok(SwcLine::Sample(s))) if s.x == 16777217_f64));

    let mut single = parse_swc_lines_with_precision::<_, AnyStructure, f32>(input);
    assert!(matches!(single.next(), Some(Ok(SwcLine::Sample(s))) if s.x == 16777216_f32));
    let mut lines = SwcLines::<AnyStructure, _, f32>::new(input).unwrap();
    assert!(matches!(lines.next(), Some(Ok(SwcLine::Sample(s))) if s.x == 16777216_f32));
}

#[test]
fn invalid_single_precision_radius_reports_float_error() {
    let sample = "1 1 0 0 0 bad -1".parse::<SwcSample<AnyStructure, f32>>();
    assert!(matches!(sample, Err(SampleParseError::FloatField(_))));
}
