fn main() {
    if let Err(error) = vertical_poo_bridge::cli::run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
